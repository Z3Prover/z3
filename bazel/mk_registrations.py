"""Generate z3_registrations.cpp to retain registrations in static links."""

import argparse
from pathlib import Path
import re


# Match the registration macros checked by cmake/z3_generate_registrations.cmake.
REGISTRATION = re.compile(
    rb"^[ \t]*Z3_ADD_(?:TACTIC|PROBE|SIMPLIFIER)[ \t]*\(", re.MULTILINE
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("src_marker", type=Path, help="file at the root of src/")
    parser.add_argument("headers", type=Path, help="list of include names relative to src/")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()

    headers = args.headers.read_text(encoding="utf-8").splitlines()
    with args.output.open("w", encoding="utf-8", newline="\n") as output:
        for header in sorted(headers):
            if REGISTRATION.search((args.src_marker.parent / header).read_bytes()):
                output.write(f'#include "{header}"\n')
        output.write("\nvoid z3_link_registrations() {}\n")


if __name__ == "__main__":
    main()
