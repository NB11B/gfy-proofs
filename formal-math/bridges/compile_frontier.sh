#!/usr/bin/env bash
# Usage: GLN_REPO=/path/to/gln ./compile_frontier.sh
exec "$(dirname "$0")/compile_one.sh" FrontierTriple FrontierMultOne
