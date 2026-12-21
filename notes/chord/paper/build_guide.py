#!/usr/bin/env python3
"""Typeset the short guide from REVIEW.md using Pandoc and Tectonic."""

import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]
OUT = ROOT / "build" / "manuscript"

PREAMBLE = r"""\documentclass[a4paper,11pt]{article}
\usepackage[margin=24mm,headheight=15pt,headsep=11mm,footskip=14mm]{geometry}
\usepackage{amsmath,amssymb,xcolor,fancyhdr,enumitem,hyperref}
\definecolor{ink}{HTML}{143153}
\definecolor{water}{HTML}{006964}
\hypersetup{colorlinks=true,urlcolor=water,filecolor=water,linkcolor=water,
pdftitle={Reviewing the Erdos matching conjecture}}
\pagestyle{fancy}\fancyhf{}
\fancyhead[L]{\small\sffamily\color{water}\bfseries EXTREMAL SET THEORY}
\fancyhead[R]{\small\sffamily\color{water}REVIEW GUIDE \enspace / \enspace \thepage}
\fancyfoot[L]{\small\color{ink}Source links are relative to the repository root.}
\fancyfoot[R]{\small\color{water}\texttt{REVIEW.md}}
\setlength{\parskip}{5pt}\setlength{\parindent}{0pt}
\setlist{itemsep=9pt,topsep=2pt,leftmargin=1.6em}
\renewcommand{\section}[1]{{\LARGE\color{ink}\bfseries #1\par}\vspace{2mm}}
\renewcommand{\subsection}[1]{\par\addvspace{4mm}{\large\color{ink}\bfseries #1\par}}
\setlength{\emergencystretch}{3em}
\renewcommand{\texttt}[1]{{\small\ttfamily #1}}
\urlstyle{same}
\begin{document}
\linespread{1.22}\selectfont
"""

def main():
    OUT.mkdir(exist_ok=True, parents=True)
    pages = (ROOT / "REVIEW.md").read_text(encoding="utf-8").split("<!-- page -->")
    if len(pages) != 2:
        raise SystemExit("Expected one page break")
    parts = []
    for page in pages:
        result = subprocess.run(
            [os.environ.get("PANDOC", "pandoc"), "-f", "markdown", "-t", "latex", "--wrap=none"],
            check=True, text=True, input=page, capture_output=True,
        )
        parts.append(result.stdout)
    source = PREAMBLE + "\n\\clearpage\n".join(parts) + "\n\\end{document}\n"
    (OUT / "ReviewGuide.tex").write_text(source, encoding="utf-8")
    cmd = [os.environ.get("TECTONIC", "tectonic"), "--keep-logs"]
    if os.environ.get("CACHED_ONLY") == "1":
        cmd.append("-C")
    subprocess.run([*cmd, "ReviewGuide.tex"], cwd=OUT, check=True)
    log = (OUT / "ReviewGuide.log").read_text(encoding="utf-8")
    if any(w in log for w in ("Overfull", "Missing character", "undefined references")):
        raise SystemExit("Check typesetting diagnostics")
    count = subprocess.check_output(["pdfinfo", "ReviewGuide.pdf"], cwd=OUT, text=True)
    if next(line.split()[-1] for line in count.splitlines() if line.startswith("Pages:")) != "2":
        raise SystemExit("Guide exceeds two pages")

if __name__ == "__main__":
    main()
