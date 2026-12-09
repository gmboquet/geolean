# Earth Challenge mathematical claim intake

Build with `python3 tools/build_earth_challenge_math_claim_intake.py` and check
with `python3 tools/build_earth_challenge_math_claim_intake.py --check`.

The index joins verified original-PDF hashes to source IDs, paper families and
candidate equation page/line anchors. Each ID resolves to the current shared
dependency graph in `paper_routes.jsonl.gz`. It stores no paper prose or
figures. The PDF rights audit remains metadata for separate handling of paper
text, images, data and author code; it does not exclude mathematical methods
from proof triage.

The current index covers 13,461 intact original-PDF source records and 40,253
unverified OCR equation anchors. One further fulltext receipt has a missing
original PDF payload and is recorded as an access blocker. Of the indexed
sources, 2,509 lack the explicit CC-BY text cue or have conflicting rights
cues. The anchors are not checked equations or Lean
proofs. Original-page equation review, assumption binding, kernel proofs and
independent V&V remain open.

SciCert checks this queue with
`python3 -m scicert.evidence.earth_challenge_math_claim_intake --geolean-root
../geolean --corpus-root /Volumes/KINGSTON/earth_challenge_experiments`. Its
result is `UNVERIFIED_MATH_CANDIDATES_ONLY`, never a certificate.
