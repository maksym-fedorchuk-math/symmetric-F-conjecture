# The symmetric F-conjecture through 74 markings

Download the eight ZIP files and SHA256SUMS.txt into one directory. Check the archive bytes with `sha256sum -c SHA256SUMS.txt`. Extract each archive into its own directory. Run each command from the directory containing the specified script.

| Archive | Replay command |
|---|---|
| Through 66 | `python -B replay.py` |
| 67–70 | `python -Bu research.py audit 67 70 --workers 3` |
| Individual archives 71, 72, 73, 74 | `python -Bu research.py audit N N --workers 3` (replace both N values with the total) |
| Uniform transfer | `python -B verify_project.py` |
| Consecutive-mass addendum | `python -B replay.py` |

The complete finite census covers 17,022 strict partitions, 4,723,234 proper cuts and 155,232 singleton equalities. The uniform-transfer verifier checks separate formal family results. The addendum verifier checks the counterexample to consecutive-mass ascent, including 611,501 F-curve degrees and 1,024 coarse cuts.
