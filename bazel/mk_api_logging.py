"""Run update_api with the directory of the declared api_log_macros.h output."""

from pathlib import Path
import sys

import update_api


if __name__ == "__main__":
    update_api.generate_files(sys.argv[2:], api_output_dir=Path(sys.argv[1]).parent)
