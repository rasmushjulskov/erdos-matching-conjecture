set -eu
python3 -B -S "$X/plan.py" "$K" "$B" >"$K/stages.log"
head -1 "$K/stages.log"
python3 -B -S "$X/policy.py" "$K"
python3 -B -S "$X/writer.py" "$K" "$W"
