"""Build the manuscript with pdfLaTeX in a temporary directory."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine",default="pdflatex",help="pdfLaTeX executable")
    parser.add_argument("--out",type=Path,default=Path("main.pdf"),help="destination PDF")
    args=parser.parse_args()
    source=Path(__file__).resolve().parent
    target=args.out.resolve()
    env={**os.environ,"SOURCE_DATE_EPOCH":"1797033600","FORCE_SOURCE_DATE":"1","TZ":"UTC"}
    with tempfile.TemporaryDirectory() as name:
        for _ in range(3):
            subprocess.run([args.engine,"-no-shell-escape","-halt-on-error","-interaction=nonstopmode",
                            "-file-line-error",f"-output-directory={name}","main.tex"],
                           cwd=source,env=env,check=True)
        log=(Path(name)/"main.log").read_text(encoding="utf-8",errors="replace")
        if any(word in log for word in ("undefined references","undefined citations","Missing character:","Overfull \\hbox","Overfull \\vbox")):
            raise RuntimeError("Unresolved reference, missing glyph, or typesetting overflow. Review the output.")
        target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(Path(name)/"main.pdf",target)
    print(target)

if __name__=="__main__":
    main()
