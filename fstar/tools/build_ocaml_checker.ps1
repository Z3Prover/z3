<#
.SYNOPSIS
  Builds the standalone, self-contained native proof-checker executable
  described in fstar/docs/OCAML_CHECKER_REPORT.md.

.DESCRIPTION
  This pipeline runs on Windows (with WSL) or directly on Linux:

    Phase 0 (Windows, CMake): build Z3 from this checkout and install it
    under build\install. Every F*/Pulse invocation selects that installed
    executable explicitly, including verification, extraction, and tests.

    Phase 1 (Windows, fstar.exe): type-check the shared typed checker,
    and direct native marshaler, caching a `.checked` file per module
    (fstar.exe's OCaml-extraction backend requires every module --
    including the one being extracted, not just its dependencies -- to
    already have a `.checked` file on disk, so F*'s batch dependency engine
    checks and caches them bottom-up). Then re-invoke
    fstar.exe with `--codegen OCaml` against those caches to produce a
    plain `.ml` file per module under `--odir`.

    Phase 2 (WSL, CMake + ocamlfind ocamlopt): build and install static libz3 and
    its official OCaml bindings from this checkout, then compile the extracted `.ml`
    files together with the Z3.Native.Api foreign implementation and runtime shim
    (`fstar/runtime/ocaml/*.ml` -- see OCAML_CHECKER_REPORT.md for why a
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

.PARAMETER PriorityModules
  Comma-separated changed F* module names. With RunTests, verify changed tests
  and their test dependencies before unrelated tests, without reducing scope.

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

.PARAMETER VerificationJobs
  Maximum concurrent F* verification processes (default: 4). Set to 1 for
  serial interface-safe batching or on memory-constrained machines.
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
  [string]$PriorityModules = "",
  [switch]$RunTests,
  [switch]$ProfileChecker,
  [switch]$BuildCherry,
  [string]$CherryFstarExe = "",
  [ValidateRange(1, 256)]
  [int]$VerificationJobs = 4,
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
    "fStar_UInt.ml", "fStar_FunctionalExtensionality.ml", "FStar_Seq_Base.ml", "FStar_BitVector.ml",
    "Z3_Util_List.ml",
    "Z3_Ast_Syntax.ml", "Z3_Ast_Tags.ml", "Z3_Ast_Scope.ml", "Z3_Ast_Binding.ml", "Z3_Ast_Substitution.ml", "Z3_Datatype_Syntax.ml", "Z3_Array_Semantics.ml", "Z3_Seq_Semantics.ml", "Z3_Bv_Xnor.ml", "Z3_Bv_Semantics.ml", "Z3_Ast_Operators.ml",
    "Z3_Proof_Semantics.ml", "Z3_Proof_Index.ml", "Z3_Definition_Syntax.ml", "Z3_Util_IdTable.ml", "Z3_Util_ProofSet.ml",
    "Z3_Proof_ClausalSemantics.ml", "Z3_Proof_Clause.ml", "Z3_Proof_Observation_Syntax.ml",
    "Z3_Bool_Semantics.ml", "Z3_Bool_TruthTable.ml",     "Z3_Bool_Syntax.ml", "Z3_Bool_NormalForm.ml", "Z3_Bool_Rewrite.ml", "Z3_Bool_Conjunction.ml",
    "Z3_Proof_Commutativity.ml", "Z3_Proof_Distinct.ml", "Z3_Array_Syntax.ml",
    "Z3_Definition_Recognition.ml",
    "Z3_Arith_Linear_Semantics.ml", "Z3_Arith_Linear_Syntax.ml", "Z3_Arith_Polynomial.ml", "Z3_Arith_Syntax.ml", "Z3_Array_EqualitySyntax.ml",
    "Z3_Arith_Integer_Rewrite.ml", "Z3_Arith_RewritePolynomial.ml", "Z3_Arith_RewriteIntegral.ml",
    "Z3_Arith_Real_RewriteCast.ml", "Z3_Arith_RewriteSign.ml", "Z3_Arith_Real_RewriteBound.ml",
    "Z3_Arith_Real_RewriteFloorPredicate.ml", "Z3_Arith_Real_RewriteZero.ml",
    "Z3_Arith_Real_RewriteConsecutive.ml", "Z3_Arith_Real_RewriteProductSign.ml",
    "Z3_Arith_Real_RewriteCastComparison.ml",
    "Z3_Proof_ConditionalRewrite.ml",
    "Z3_Arith_Nonlinear_Lemma.ml", "Z3_Arith_Factor.ml", "Z3_Arith_Linear_Certificate.ml", "Z3_Arith_Linear_ReplaySyntax.ml", "Z3_Arith_Linear_GomorySyntax.ml", "Z3_Arith_Integer_Lattice.ml", "Z3_Arith_Linear_IntegerCutSyntax.ml", "Z3_Arith_Integer_Division.ml", "Z3_FiniteField_Certificate.ml",
    "Z3_Quantifier_Nnf.ml", "Z3_Quantifier_Vacuity.ml", "Z3_Quantifier_Pull.ml",
    "Z3_Quantifier_Instantiation.ml",
    "Z3_Quantifier_Skolem.ml",
    "Z3_Lambda_Syntax.ml",     "Z3_Bv_Syntax.ml", "Z3_Bv_Linear.ml", "Z3_Bv_Bitwise.ml", "Z3_Bv_Slice.ml",
    "Z3_Bv_Equality.ml", "Z3_Bv_UnsignedSplit.ml", "Z3_Bv_PowerOfTwo.ml", "Z3_Bv_BlockArithmetic.ml",
    "Z3_Bv_SelfShift.ml", "Z3_Bv_PowerContext.ml", "Z3_Bv_ShiftProduct.ml", "Z3_Bv_ShiftCompose.ml",
    "Z3_Bv_OffsetOrder.ml",     "Z3_Bv_Conversion.ml", "Z3_Bv_Overflow.ml", "Z3_Bv_Signed.ml", "Z3_Bv_Division.ml", "Z3_Bv_Distribution.ml",
    "Z3_Bv_SymbolicRotate.ml", "Z3_Bv_RemainderBound.ml", "Z3_Bv_ScopedConcat.ml",
    "Z3_Bv_RewriteDispatch.ml", "Z3_Bv_FreshSyntax.ml",
    "Z3_Datatype_Value.ml", "Z3_Datatype_Signature.ml", "Z3_Proof_Normalize.ml",
    "Z3_Proof_Syntax.ml", "Z3_Proof_CongruenceSyntax.ml", "Z3_Proof_RelationalRule.ml", "Z3_Proof_ModusPonens.ml", "Z3_Proof_Node.ml", "Z3_Document_Syntax.ml", "Z3_Document_Preparation.ml", "Z3_Document_Replay.ml", "Z3_Proof_BinderScope.ml", "Z3_Proof_ClauseSoundness.ml",
    "Z3_Arith_Swine_Power.ml", "Z3_Arith_Integer_Power.ml", "Z3_Arith_Integer_Indexed.ml",
    "Z3_Arith_Integer_RewriteIndexed.ml", "Z3_Arith_Integer_RewritePowerProduct.ml",
    "Z3_Arith_Real_Power_Model.ml", "Z3_Arith_Real_RewritePower.ml",
    "Z3_Arith_Integer_Semantics.ml", "Z3_Semantics_Core.ml", "Z3_Proof_DistinctRewrite.ml", "Z3_Arith_Soundness.ml", "Z3_Arith_RewriteDispatch.ml", "Z3_Arith_Integer_SplitReplay.ml", "Z3_Arith_Integer_DivisionSoundness.ml", "Z3_Arith_Integer_RewriteModular.ml", "Z3_Arith_Integer_RewriteQuotient.ml", "Z3_Arith_Integer_RewritePowerChoice.ml", "Z3_Arith_Integer_RewriteDivision.ml",
    "Z3_Arith_Real_Semantics.ml", "Z3_Arith_Real_Linear.ml", "Z3_Arith_Real_Order.ml",
    "Z3_Arith_Real_Product.ml", "Z3_Quantifier_Semantics.ml", "Z3_Datatype_Soundness.ml", "Z3_Quantifier_SkolemSoundness.ml", "Z3_Quantifier_DependentSkolem.ml", "Z3_Quantifier_NnfReplay.ml", "Z3_Quantifier_ExistentialDer.ml", "Z3_Arith_Integer_Bounds.ml", "Z3_Arith_Real_Bounds.ml", "Z3_Arith_Real_Nonnegative.ml", "Z3_Arith_Real_GreaterOne.ml", "Z3_Arith_Real_DivisionClause.ml", "Z3_Arith_Integer_QuotientClause.ml", "Z3_Definition_Conditional.ml", "Z3_Arith_IteAdd.ml", "Z3_Proof_Checker.ml",
    "Z3_FiniteField_Tags.ml", "Z3_Native_Api.ml", "Z3_Native_Proof.ml", "Z3_Native_Cli.ml", "main.ml"
  )
  if ($ProfileChecker) { $order = @("Z3_Util_Profile.ml") + $order }
  $extracted = @($order | Where-Object {
    -not (Test-Path (Join-Path (Join-Path $fstarDir "runtime/ocaml") $_))
  })

  # The extracted modules and the interface the OCaml runtime implements are the checker's
  # roots; their F* dependency closure must be verified before extraction.
  $manifest = Get-Content (Join-Path $PSScriptRoot "checker_modules.json") -Raw | ConvertFrom-Json
  $byName = @{}
  foreach ($source in (@($manifest.modules) + @($manifest.tests))) {
    if ($source.EndsWith('.fst')) {
      $name = [IO.Path]::GetFileNameWithoutExtension($source).Replace('.', '_')
      $byName[$name] = $source
    }
  }
  $roots = @($extracted | Where-Object { -not $_.StartsWith("FStar_") } | ForEach-Object {
    $name = $_ -replace '\.ml$', ''
    if (-not $byName.ContainsKey($name)) { throw "Unregistered OCaml root: $name" }
    $byName[$name]
  }) + @("glue/native/Z3.Native.Api.fsti")
  $python = if ($windowsHost) { "python" } else { "python3" }
  $scopeArgs = @("--fstar", $FstarExe, "--backend", "ocaml")
  if ($RunTests) { $scopeArgs += "--full" }
  if ($PriorityModules) {
    foreach ($module in ($PriorityModules -split ',')) {
      $module = $module.Replace('\', '/')
      if ($module -notin $manifest.tests -and $module -notin $manifest.modules) { throw "Invalid priority module" }
      $scopeArgs += @("--prioritize", $module)
    }
  }
  if ($ReportDir) { $scopeArgs += @("--report", (Join-Path $ReportDir "scope-ocaml.json")) }
  $scopeOutput = & $python (Join-Path $PSScriptRoot "checker_scope.py") @scopeArgs @roots
  if ($LASTEXITCODE -ne 0) { throw "Checker module selection failed" }
  $scope = ($scopeOutput -join "`n") | ConvertFrom-Json
  $modules = @($scope.modules)
  $scopeName = if ($RunTests) { "full" } else { "checker-only" }
  Write-Host "Verification scope ${scopeName}: $($modules.Count) modules, $(@($scope.tests).Count) tests"
  if ($scope.priority_tests.Count) {
    Write-Host "Candidate-first test roots: $($scope.priority_tests -join ', ')"
  }

  Write-Host "=== Phase 1a: type-check + cache ==="
  $sources = $modules + @($scope.tests)
  & $python (Join-Path $PSScriptRoot "verify_checker.py") --fstar $FstarExe `
      --cache-dir $CacheDir --smt $Z3Exe --z3version $z3Version --jobs $VerificationJobs @sources
  if ($LASTEXITCODE -ne 0) { throw "F* verification failed" }
  $missing = $sources | Where-Object {
    -not (Test-Path (Join-Path $CacheDir "$([IO.Path]::GetFileName($_)).checked"))
  }
  if ($missing) { throw "Failed to cache: $($missing -join ', ')" }

  Write-Host "=== Phase 1b: extract to OCaml ==="
  # Custard extracts the whole program in one run. Every module of the checker's dependency
  # closure (every registered production module with -RunTests) is a root, so the hand-written
  # OCaml driver can use any of its definitions;
  # --custard_split keeps one OCaml module per F* module, which the driver and the link
  # order below rely on.
  $entryModules = $scope.entries | ForEach-Object { "--custard_entry_module"; [IO.Path]::GetFileNameWithoutExtension($_) }
  $sourceIncludes = $scope.include_dirs | ForEach-Object { "--include"; $_ }
  & $FstarExe --warn_error '@1..999' --codegen OCaml --custard_split --cache_dir $CacheDir --include $CacheDir `
      @sourceIncludes --odir $extractDir --smt $Z3Exe --z3version $z3Version @entryModules (Join-Path $fstarDir 'glue/native/Z3.Native.Proof.fst')
  if ($LASTEXITCODE -ne 0) { throw "OCaml extraction failed" }

  # Custard can inline the IdTable adapter entirely into Proof.Index.
  if (-not (Test-Path (Join-Path $extractDir "Z3_Util_IdTable.ml"))) {
    $order = @($order | Where-Object { $_ -ne "Z3_Util_IdTable.ml" })
    $extracted = @($extracted | Where-Object { $_ -ne "Z3_Util_IdTable.ml" })
  }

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
  z3ml.cmxa `$test_objects test_native_bridge.ml -o native-tests
./native-tests
"@
    if ($ProfileChecker) {
      $testScript += @"

cp "$wslFstarDir/tools/test_ocaml_profile.ml" .
ocamlfind ocamlopt -warn-error +a -package unix -linkpkg \
  Z3_Util_Profile.cmx test_ocaml_profile.ml -o profile-tests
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
  --fstar "$CherryFstarExe" --z3-install "`$z3_install" --verification-jobs $VerificationJobs \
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
  if [ -f "$wslFstarDir/runtime/ocaml/`$module" ]; then
    cp "$wslFstarDir/runtime/ocaml/`$module" "$shellBuildDir/"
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
# (Z3.Proof.BinderScope.name_length), calls the stand-in runtime/ocaml/fStar_String.ml instead, which
# decodes like the Cherry runtime's FStar.String, in a loop. A changed realization, another use
# of it, or any other use of Batteries stops the build here.
list_of_string='(fun s -> BatList.init (BatUTF8.length s) (fun i -> BatUChar.code (BatUTF8.get s i)))'
users=`$(grep -lF "`$list_of_string" $extractedOrderStr || true)
uses=`$(cat $extractedOrderStr | grep -oF "`$list_of_string" | wc -l || true)
if [ "`$users" != Z3_Proof_BinderScope.ml ] || [ "`$uses" != 1 ]; then
  echo "expected one Batteries list_of_string, in Z3_Proof_BinderScope.ml; found `$uses in: `$users" >&2
  exit 1
fi
sed -i 's/(fun s -> BatList\.init (BatUTF8\.length s) (fun i -> BatUChar\.code (BatUTF8\.get s i)))/FStar_String.list_of_string/' Z3_Proof_BinderScope.ml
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
link_objects=`$(echo "`$link_order" | sed 's/\.ml/.cmx/g')
test_objects=`$(echo "`$test_order" | sed 's/\.ml/.cmx/g')
ocamlfind ocamlopt -warn-error +a -package zarith,unix -I "`$z3_install/lib/ocaml/z3" \
  -c `$link_order
ocamlfind ocamlopt -warn-error +a -package zarith,unix -linkpkg -I "`$z3_install/lib/ocaml/z3" \
  -ccopt "-L`$z3_install/lib" \
  z3ml.cmxa `$link_objects -o checker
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
