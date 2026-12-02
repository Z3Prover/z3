<#
.SYNOPSIS
  Builds the standalone, self-contained native proof-checker executable
  described in fstar/OCAML_CHECKER_REPORT.md.

.DESCRIPTION
  This pipeline runs on Windows (with WSL) or directly on Linux:

    Phase 0 (Windows, CMake): build Z3 from this checkout and install it
    under build\install. Every F*/Pulse invocation selects that installed
    executable explicitly, including verification, extraction, and tests.

    Phase 1 (Windows, fstar.exe): type-check the shared typed checker,
    and direct native marshaler, caching a `.checked` file per module
    (fstar.exe's OCaml-extraction backend requires every module --
    including the one being extracted, not just its dependencies -- to
    already have a `.checked` file on disk, so this is done bottom-up,
    one module at a time). Then re-invoke
    fstar.exe with `--codegen OCaml` against those caches to produce a
    plain `.ml` file per module under `--odir`.

    Phase 2 (WSL, CMake + ocamlfind ocamlopt): build and install static libz3 and
    its official OCaml bindings from this checkout, then compile the extracted `.ml`
    files together with the Z3Native foreign implementation and runtime shim
    (`fstar/ocaml_runtime/*.ml` -- see OCAML_CHECKER_REPORT.md for why a
    hand-written shim is used instead of linking the bundled
    `fstar.cmxa`) and `main.ml` (the stdin/file CLI wrapper) into one
    native executable that solves, marshals, and checks in process
    without Python, JSON, external solver processes, or runtime F* invocation.
    The kernel itself never calls Z3.

  Requires (see OCAML_CHECKER_REPORT.md "Reproducing the build" for the
  one-time setup of these):
    - fstar.exe, CMake, and a Windows C++20 compiler environment.
    - WSL with an opam switch named 'fstar53' using OCaml 5.3.0 (the
      OCaml release whose `.cmi` magic number matches this F*
      distribution's own build -- see the report for how this was
      determined), Zarith, CMake, Python 3 for Z3's build-time code
      generation, and a C++20 compiler.

.PARAMETER WslBuildDir
  Where to copy the built executable *inside WSL* (default:
  ~/z3checker/checker). Printed at the end as a `wsl <path>` command.

.PARAMETER Z3WindowsBuildDir
  Windows CMake build directory for the F*/Pulse SMT solver (default: build).

.PARAMETER Z3InstallDir
  Windows installation prefix (default: build\install). Verification and
  extraction use bin\z3.exe from this installation, never a system solver.

.PARAMETER CacheDir
  Optional existing F* cache directory. Modules are still checked for
  source/dependency changes before extraction.

.PARAMETER ExtractDir
  Optional OCaml extraction directory, including the temporary native build script.
  Defaults to fstar/build_extract/native. Set it to keep all outputs outside the source checkout.

.PARAMETER Z3BuildDir
  WSL CMake build directory for the static Z3 library and official OCaml bindings.
  They are installed under this directory's install subdirectory before linking.

.PARAMETER RunTests
  Full scope: verify every registered module and F*/Pulse regression in
  tools/checker_modules.json and execute native bridge, CLI, and Cherry tests.
  Without it, only the production modules in F*'s dependency closure of the
  extracted checker modules are verified, and no test is built or run.

.PARAMETER ReportDir
  Optional directory for scope-ocaml.json and scope-cherry.json, which record
  the source revision, scope, and selected modules of this build.

.PARAMETER ProfileChecker
  Instrument copied OCaml sources for per-rule/function time, allocation,
  and recursive expression-visit counts. Set Z3_FSTAR_PROFILE=1 at runtime
  to emit JSON records prefixed by "profile" on stderr. Use a separate
  WslBuildDir; instrumented timings
  include profiling overhead and are not production performance measurements.

.PARAMETER BuildCherry
  Also verify and compile a standalone Cherry C/C++ checker under
  WslBuildDir/cherry. Requires Linux GCC 15+ and a Cherry-capable Linux
  F* executable, supplied with CherryFstarExe (a WSL path on Windows).

.PARAMETER BuildJobs
  Maximum parallel C++ build jobs. On Linux the same Z3 installation is
  used for verification and native linking; WslBuildDir is a local output
  directory and Z3BuildDir is unused.
#>
param(
  [string]$FstarExe = "C:\fstar\fstar\bin\fstar.exe",
  [string]$Z3WindowsBuildDir = "",
  [string]$Z3InstallDir = "",
  [string]$OpamSwitch = "fstar53",
  [string]$WslDistribution = "",
  [string]$WslBuildDir = "~/z3checker",
  [string]$Z3BuildDir = "~/z3-native-ffi-build",
  [string]$CacheDir = "",
  [string]$ExtractDir = "",
  [string]$ReportDir = "",
  [switch]$RunTests,
  [switch]$ProfileChecker,
  [switch]$BuildCherry,
  [string]$CherryFstarExe = "",
  [ValidateRange(1, 256)]
  [int]$BuildJobs = 16
)

$ErrorActionPreference = "Continue"
$fstarDir = Split-Path -Parent $PSScriptRoot  # .../fstar
$repoDir = Split-Path -Parent $fstarDir
$originalPath = $env:PATH
$windowsHost = [Environment]::OSVersion.Platform -eq [PlatformID]::Win32NT
if ($BuildCherry -and -not $CherryFstarExe) {
  throw "-BuildCherry requires -CherryFstarExe pointing to a Cherry-capable Linux F*"
}
if (-not $Z3WindowsBuildDir) { $Z3WindowsBuildDir = Join-Path $repoDir "build" }
if (-not $Z3InstallDir) { $Z3InstallDir = Join-Path $Z3WindowsBuildDir "install" }
$Z3WindowsBuildDir = [IO.Path]::GetFullPath($Z3WindowsBuildDir)
$Z3InstallDir = [IO.Path]::GetFullPath($Z3InstallDir)
if ($ReportDir) { $ReportDir = [IO.Path]::GetFullPath($ReportDir) }
Push-Location $fstarDir
try {
  Write-Host "=== Phase 0: build and install the F*/Pulse SMT solver ==="
  $nativeOptions = @()
  if (-not $windowsHost) {
    $nativeOptions = @(
      "-DBUILD_SHARED_LIBS=OFF", "-DZ3_BUILD_OCAML_BINDINGS=ON",
      "-DZ3_INSTALL_OCAML_BINDINGS=ON",
      "-DCMAKE_INSTALL_LIBDIR=lib", "-DZ3_OCAML_PACKAGE_INSTALLDIR=lib/ocaml/z3",
      "-DZ3_OCAML_STUB_INSTALLDIR=lib/ocaml/stublibs"
    )
  }
  & cmake -S $repoDir -B $Z3WindowsBuildDir -DCMAKE_BUILD_TYPE=Release `
      "-DCMAKE_INSTALL_PREFIX=$Z3InstallDir" -DZ3_BUILD_EXECUTABLE=ON `
      -DZ3_BUILD_TEST_EXECUTABLES=OFF -DZ3_ENABLE_EXAMPLE_TARGETS=OFF @nativeOptions
  if ($LASTEXITCODE -ne 0) { throw "Z3 configuration failed" }
  & cmake --build $Z3WindowsBuildDir --config Release --parallel $BuildJobs
  if ($LASTEXITCODE -ne 0) { throw "Z3 build failed" }
  & cmake --install $Z3WindowsBuildDir --config Release
  if ($LASTEXITCODE -ne 0) { throw "Z3 installation failed" }
  $binaryName = if ($windowsHost) { "z3.exe" } else { "z3" }
  $Z3Exe = Join-Path (Join-Path $Z3InstallDir "bin") $binaryName
  $env:PATH = "$(Join-Path $Z3InstallDir 'bin')$([IO.Path]::PathSeparator)$originalPath"

  if (-not $CacheDir) { $CacheDir = Join-Path $fstarDir "build_cache" }
  if (-not $ExtractDir) { $ExtractDir = Join-Path (Join-Path $fstarDir "build_extract") "native" }
  $extractDir = [IO.Path]::GetFullPath($ExtractDir)
  New-Item -ItemType Directory -Force -Path $CacheDir | Out-Null
  New-Item -ItemType Directory -Force -Path $extractDir | Out-Null

  $versionOutput = & $Z3Exe -version 2>&1
  $versionMatch = [regex]::Match(($versionOutput -join "`n"), '\bZ3 version ([0-9]+\.[0-9]+\.[0-9]+)\b')
  if ($LASTEXITCODE -ne 0 -or -not $versionMatch.Success) {
    throw "Cannot determine F* SMT solver version from '$Z3Exe': $versionOutput"
  }
  $z3Version = $versionMatch.Groups[1].Value
  Write-Host "Installed F*/Pulse SMT solver: $Z3Exe ($versionOutput)"

  # Ghost-only semantic modules emit no OCaml files.
  $order = @(
    "prims.ml", "Custard_Prims.ml", "fStar_Pervasives.ml", "fStar_Pervasives_Native.ml", "fStar_List_Tot_Base.ml", "fStar_String.ml",
    "fStar_UInt.ml", "fStar_FunctionalExtensionality.ml",
    "Z3List.ml",
    "Z3AstTheory.ml", "Z3OperatorTags.ml", "Z3ExprScope.ml", "Z3ExprBinding.ml", "Z3Substitution.ml", "Z3DatatypeSyntax.ml", "Z3ArrayTheory.ml", "Z3SeqTheory.ml", "Z3BvTheory.ml", "Z3ValueTheory.ml", "Z3CanonicalOps.ml",
    "Z3ProofTheory.ml", "Z3ProofIndex.ml", "Z3DefinitionSyntax.ml", "Z3IdTable.ml", "Z3ProofSet.ml",
    "Z3ClausalSemantics.ml", "Z3ClauseSyntax.ml", "Z3ResolutionProofTheory.ml", "Z3ObservationalSyntax.ml", "Z3ObservationalEquality.ml",
    "Z3BasicExprTheory.ml", "Z3BoundedBoolEquiv.ml", "Z3BooleanSyntax.ml", "Z3BooleanNormalForm.ml", "Z3BooleanRewriteSyntax.ml",
    "Z3CommutativitySyntax.ml", "Z3BooleanRewrite.ml", "Z3DistinctAst.ml", "Z3DistinctEmbed.ml", "Z3ArraySyntax.ml",
    "Z3ArrayLemma.ml", "Z3ArrayRewrite.ml", "Z3DefinitionRecognition.ml",
    "Z3ScopedModel.ml", "Z3LinearArithmeticTheory.ml", "Z3LinearArithmeticAst.ml", "Z3PolynomialSemantics.ml", "Z3ArithmeticSyntax.ml", "Z3ArrayEqualitySyntax.ml",
    "Z3LinearArithmeticEmbed.ml", "Z3ArithmeticRewrite.ml", "Z3IntegerRewriteSyntax.ml", "Z3ConditionalRewriteSyntax.ml",
    "Z3NlaLemma.ml", "Z3ArithmeticFactorSyntax.ml", "Z3LpCertificate.ml", "Z3LpReplaySyntax.ml", "Z3LpGomorySyntax.ml", "Z3IndependentIntegerLatticeSyntax.ml", "Z3LpIntegerCutSyntax.ml", "Z3LpIntegerCut.ml", "Z3IntegerDivisionSyntax.ml", "Z3FiniteFieldLemma.ml", "Z3FiniteFieldCertificate.ml", "Z3FiniteFieldPac.ml",
    "Z3QuantifierNnfSyntax.ml", "Z3QuantifierVacuitySyntax.ml", "Z3QuantifierPullSyntax.ml", "Z3BinderSubstitution.ml",
    "Z3QuantifierInstantiationSyntax.ml", "Z3QuantifierReduce.ml", "Z3DestructiveEquality.ml",
    "Z3QuantifierDer.ml", "Z3SkolemSyntax.ml", "Z3Skolemization.ml",
    "Z3LambdaSyntax.ml", "Z3LambdaRewrite.ml", "Z3ArrayEquality.ml", "Z3BvLemma.ml", "Z3StandardModel.ml", "Z3BvWord.ml", "Z3BvOrder.ml", "Z3BvExtract.ml", "Z3BvExhaustive.ml", "Z3BvAddNormalize.ml", "Z3BvSyntax.ml", "Z3BvFreshSyntax.ml", "Z3BvFresh.ml", "Z3BvFreshModel.ml", "Z3DatatypeLemma.ml",
    "Z3DatatypeValue.ml", "Z3DatatypeSignature.ml", "Z3TheoryNormalizeSyntax.ml", "Z3TheoryNormalize.ml",
    "Z3UnifiedProofSyntax.ml", "Z3CongruenceSyntax.ml", "Z3RelationalRuleSyntax.ml", "Z3ModusPonensSyntax.ml", "Z3UnifiedNode.ml", "Z3DocumentSyntax.ml", "Z3DocumentPreparation.ml", "Z3DocumentReplay.ml", "Z3BinderScopeSyntax.ml", "Z3UnifiedProof.ml", "Z3ProofDocument.ml", "Z3ClauseProof.ml",
    "Z3SortedInteger.ml", "Z3SortedSemantics.ml", "Z3SortedArithmetic.ml", "Z3IndependentIntegerSplitReplay.ml", "Z3SortedIntDivision.ml", "Z3SortedReal.ml", "Z3SortedRealLinear.ml", "Z3SortedRealOrder.ml",
    "Z3SortedRealProduct.ml", "Z3SortedQuantifier.ml", "Z3SortedDatatype.ml", "Z3SortedSkolem.ml", "Z3SortedDependentSkolem.ml", "Z3NnfReplay.ml", "Z3IndependentExistentialDer.ml", "Z3IndependentIntBounds.ml", "Z3IndependentRealBounds.ml", "Z3IndependentRealNonnegative.ml", "Z3IndependentRealGreaterOne.ml", "Z3IndependentRealDivisionClause.ml", "Z3IndependentIntQuotientClause.ml", "Z3IndependentConditionalDefinition.ml", "Z3IndependentIteAdd.ml", "Z3SortedProof.ml",
    "Z3FiniteFieldTags.ml", "Z3Native.ml", "Z3NativeProof.ml", "Z3NativeMain.ml", "main.ml"
  )
  if ($ProfileChecker) { $order = @("Z3Profile.ml") + $order }
  $extracted = @($order | Where-Object {
    -not (Test-Path (Join-Path (Join-Path $fstarDir "ocaml_runtime") $_))
  })

  # The extracted modules and the interface the OCaml runtime implements are the checker's
  # roots; their F* dependency closure must be verified before extraction.
  # Keep the erased definition proofs as an explicit verification root.
  $roots = @($extracted | ForEach-Object {
    $name = $_ -replace '\.ml$', ''
    if (Test-Path (Join-Path $fstarDir "$name.fst")) { "$name.fst" } else { "$name.fsti" }
  }) + @("Z3Definitions.fst", "Z3Native.fsti")
  $python = if ($windowsHost) { "python" } else { "python3" }
  $scopeArgs = @("--fstar", $FstarExe, "--backend", "ocaml")
  if ($RunTests) { $scopeArgs += "--full" }
  if ($ReportDir) { $scopeArgs += @("--report", (Join-Path $ReportDir "scope-ocaml.json")) }
  $scopeOutput = & $python (Join-Path $PSScriptRoot "checker_scope.py") @scopeArgs @roots
  if ($LASTEXITCODE -ne 0) { throw "Checker module selection failed" }
  $scope = ($scopeOutput -join "`n") | ConvertFrom-Json
  $modules = @($scope.modules)
  $scopeName = if ($RunTests) { "full" } else { "checker-only" }
  Write-Host "Verification scope ${scopeName}: $($modules.Count) modules, $(@($scope.tests).Count) tests"

  # Dependencies must be cached before their dependents are extracted.
  Write-Host "=== Phase 1a: type-check + cache ==="
  # The pinned F* profiler cannot report timings in GitHub's auto-selected message format.
  foreach ($f in $modules) {
    Write-Host "Verifying $f"
    & $FstarExe --timing --message_format human --warn_error '@1..999' --cache_checked_modules --cache_dir $CacheDir --include $CacheDir --smt $Z3Exe --z3version $z3Version $f 2>&1 |
      ForEach-Object { Write-Host $_ }
    if ($LASTEXITCODE -ne 0) { throw "F* verification failed: $f" }
  }
  $missing = $modules | Where-Object { -not (Test-Path (Join-Path $CacheDir "$_.checked")) }
  if ($missing) { throw "Failed to cache: $($missing -join ', ')" }
  foreach ($testModule in $scope.tests) {
    Write-Host "Verifying $testModule"
    & $FstarExe --timing --message_format human --warn_error '@1..999' --cache_checked_modules --cache_dir $CacheDir --include $CacheDir `
        --smt $Z3Exe --z3version $z3Version $testModule
    if ($LASTEXITCODE -ne 0) { throw "F*/Pulse regressions failed: $testModule" }
  }

  Write-Host "=== Phase 1b: extract to OCaml ==="
  # Custard extracts the whole program in one run. Every module of the checker's dependency
  # closure (every registered production module with -RunTests) is a root, so the hand-written
  # OCaml driver can use any of its definitions;
  # --custard_split keeps one OCaml module per F* module, which the driver and the link
  # order below rely on.
  $entryModules = $scope.entries | ForEach-Object { "--custard_entry_module"; $_ -replace '\.fst$', '' }
  & $FstarExe --warn_error '@1..999' --codegen OCaml --custard_split --cache_dir $CacheDir --include $CacheDir `
      --odir $extractDir --smt $Z3Exe --z3version $z3Version @entryModules Z3NativeProof.fst
  if ($LASTEXITCODE -ne 0) { throw "OCaml extraction failed" }

  Write-Host "=== Phase 2: compile native checker ==="
  if ($windowsHost) {
    $drive = $fstarDir.Substring(0, 1).ToLowerInvariant()
    $wslFstarDir = "/mnt/$drive/" + $fstarDir.Substring(3).Replace('\', '/')
    $wslExtractDir = "/mnt/" + $extractDir.Substring(0, 1).ToLowerInvariant() + "/" + $extractDir.Substring(3).Replace('\', '/')
  }
  else {
    $wslFstarDir = $fstarDir
    $wslExtractDir = $extractDir
    if ($WslBuildDir.StartsWith("~/")) { $WslBuildDir = Join-Path $HOME $WslBuildDir.Substring(2) }
    $WslBuildDir = [IO.Path]::GetFullPath($WslBuildDir)
  }
  $orderStr = $order -join " "
  $extractedOrderStr = $extracted -join " "
  $shellBuildDir = if ($WslBuildDir.StartsWith("~/")) { '$HOME/' + $WslBuildDir.Substring(2) } else { $WslBuildDir }
  $testScript = ""
  if ($RunTests) {
    $testScript = @"
cp "$wslFstarDir/tools/test_native_bridge.ml" .
ocamlfind ocamlopt -warn-error +a -package zarith,unix -linkpkg -I "`$z3_install/lib/ocaml/z3" \
  -ccopt "-L`$z3_install/lib" \
  z3ml.cmxa `$test_order test_native_bridge.ml -o native-tests
./native-tests
"@
    if ($ProfileChecker) {
      $testScript += @"

cp "$wslFstarDir/tools/test_ocaml_profile.ml" .
ocamlfind ocamlopt -warn-error +a -package unix -linkpkg \
  Z3Profile.ml test_ocaml_profile.ml -o profile-tests
Z3_FSTAR_PROFILE=1 ./profile-tests
"@
    }
  }
  $cherryScript = ""
  if ($BuildCherry) {
    $cherryTests = if ($RunTests) { "--run-tests" } else { "" }
    $cherryReport = ""
    if ($ReportDir) {
      $cherryReportDir = $ReportDir
      if ($windowsHost) {
        $cherryReportDir = "/mnt/" + $ReportDir.Substring(0, 1).ToLowerInvariant() + "/" + $ReportDir.Substring(3).Replace('\', '/')
      }
      $cherryReport = "--report `"$cherryReportDir/scope-cherry.json`""
    }
    $cherryScript = @"
python3 "$wslFstarDir/tools/build_cherry_checker.py" \
  --fstar "$CherryFstarExe" --z3-install "`$z3_install" \
  --build-dir "$shellBuildDir/cherry" $cherryTests $cherryReport
"@
  }
  $shellZ3BuildDir = if ($Z3BuildDir.StartsWith("~/")) { '$HOME/' + $Z3BuildDir.Substring(2) } else { $Z3BuildDir }
  $linkSetup = @"
z3_build="$shellZ3BuildDir"
z3_install="`$z3_build/install"
configure_z3() {
cmake -S "$wslFstarDir/.." -B "`$z3_build" -DCMAKE_BUILD_TYPE=Release \
  -DBUILD_SHARED_LIBS=OFF -DZ3_BUILD_OCAML_BINDINGS=ON \
  -DZ3_BUILD_EXECUTABLE=ON -DZ3_BUILD_TEST_EXECUTABLES=OFF -DZ3_ENABLE_EXAMPLE_TARGETS=OFF \
  -DZ3_INSTALL_OCAML_BINDINGS=ON \
  -DCMAKE_INSTALL_PREFIX="`$z3_install" -DCMAKE_INSTALL_LIBDIR=lib \
  -DZ3_OCAML_PACKAGE_INSTALLDIR=lib/ocaml/z3 -DZ3_OCAML_STUB_INSTALLDIR=lib/ocaml/stublibs
}
configure_z3 || {
  echo "Native CMake configuration failed; retrying once before compilation" >&2
  sleep 1
  configure_z3
}
cmake --build "`$z3_build" --parallel $BuildJobs
cmake --install "`$z3_build"
"@
  if (-not $windowsHost) { $linkSetup = "z3_install=`"$Z3InstallDir`"" }
  $profileScript = ""
  if ($ProfileChecker) {
    $profileScript = @"
cp "$wslFstarDir/tools/instrument_ocaml_checker.ml" extraction-tools/
(
  cd extraction-tools
  ocamlfind ocamlopt -warn-error +a -package compiler-libs.common -linkpkg \
    instrument_ocaml_checker.ml -o instrument-ocaml-checker
)
./extraction-tools/instrument-ocaml-checker $extractedOrderStr
"@
  }
  $script = @"
set -euo pipefail
export PATH="`$HOME/bin:`$PATH"
mkdir -p "$shellBuildDir"
for module in $orderStr; do
  if [ -f "$wslFstarDir/ocaml_runtime/`$module" ]; then
    cp "$wslFstarDir/ocaml_runtime/`$module" "$shellBuildDir/"
  else
    cp "$wslExtractDir/`$module" "$shellBuildDir/"
  fi
done
cd "$shellBuildDir"
# Ensure extracted modules use Prims equality, without inserting inside declarations in
# modules that already start with this open.
for module in $extractedOrderStr; do
  if ! head -n 1 "`$module" | grep -qx 'open Prims'; then
    sed -i '2a open Prims' "`$module"
  fi
done
# F*'s OCaml realization of FStar.String.list_of_string (ulib FStar.String-ocaml.fst) uses
# Batteries, which this build does not link. Its one use, the binder guard's name count
# (Z3BinderScopeSyntax.name_length), calls the stand-in ocaml_runtime/fStar_String.ml instead, which
# decodes like the Cherry runtime's FStar.String, in a loop. A changed realization, another use
# of it, or any other use of Batteries stops the build here.
list_of_string='(fun s -> BatList.init (BatUTF8.length s) (fun i -> BatUChar.code (BatUTF8.get s i)))'
users=`$(grep -lF "`$list_of_string" $extractedOrderStr || true)
uses=`$(cat $extractedOrderStr | grep -oF "`$list_of_string" | wc -l || true)
if [ "`$users" != Z3BinderScopeSyntax.ml ] || [ "`$uses" != 1 ]; then
  echo "expected one Batteries list_of_string, in Z3BinderScopeSyntax.ml; found `$uses in: `$users" >&2
  exit 1
fi
sed -i 's/(fun s -> BatList\.init (BatUTF8\.length s) (fun i -> BatUChar\.code (BatUTF8\.get s i)))/FStar_String.list_of_string/' Z3BinderScopeSyntax.ml
if grep -n 'Bat[A-Z][A-Za-z0-9_]*\.' $extractedOrderStr; then
  echo "extracted code uses Batteries, which this build does not link" >&2
  exit 1
fi
eval `$(opam env --switch=$OpamSwitch)
$linkSetup
"`$z3_install/bin/z3" -version
# compiler-libs' Main.cmi must not collide with the checker entry point.
mkdir -p extraction-tools
$profileScript
# Custard emits a specialization into the module whose dependencies it needs, so link in
# dependency order rather than in the order of the list above.
link_order=`$(ocamlfind ocamldep -sort $orderStr)
test_order=`$(echo "`$link_order" | sed 's/ main\.ml//')
ocamlfind ocamlopt -warn-error +a -package zarith,unix -linkpkg -I "`$z3_install/lib/ocaml/z3" \
  -ccopt "-L`$z3_install/lib" \
  z3ml.cmxa `$link_order -o checker
$testScript
$cherryScript
echo BUILD_OK
"@
  $scriptPath = Join-Path $extractDir "build_native_tmp.sh"
  $unixScript = $script -replace "`r`n", "`n"
  [System.IO.File]::WriteAllText($scriptPath, $unixScript, (New-Object System.Text.UTF8Encoding($false)))
  if ($windowsHost) {
    $distributionArgs = if ($WslDistribution) { @("-d", $WslDistribution) } else { @() }
    wsl @distributionArgs -e bash "$wslExtractDir/build_native_tmp.sh"
  }
  else { & bash $scriptPath }
  $wslExitCode = $LASTEXITCODE
  Remove-Item $scriptPath -ErrorAction SilentlyContinue
  if ($wslExitCode -ne 0) { throw "Native build, installation, or tests failed" }
  if ($RunTests) {
    $previousChecker = $env:Z3_FSTAR_CHECKER
    $previousDistribution = $env:Z3_FSTAR_WSL_DISTRO
    try {
      $env:Z3_FSTAR_CHECKER = "$WslBuildDir/checker"
      $env:Z3_FSTAR_WSL_DISTRO = $WslDistribution
      & $python (Join-Path $PSScriptRoot "test_native_checker.py")
      if ($LASTEXITCODE -ne 0) { throw "Native checker CLI tests failed" }
    }
    finally {
      $env:Z3_FSTAR_CHECKER = $previousChecker
      $env:Z3_FSTAR_WSL_DISTRO = $previousDistribution
    }
  }

  $launcher = if ($windowsHost) { "wsl " } else { "" }
  Write-Host "=== Done. Run with: $launcher$WslBuildDir/checker [path/to/input.smt2] ==="
  if ($BuildCherry) {
    Write-Host "=== Cherry: $launcher$WslBuildDir/cherry/checker [path/to/input.smt2] ==="
  }
}
finally {
  $env:PATH = $originalPath
  Pop-Location
}
