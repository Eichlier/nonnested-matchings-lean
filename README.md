# A Vertex-Merging Proof of the Non-Nested Three-Matching Bound in Lean 4

**Sole author**  Qingkang Geng

[English PDF](paper/main.pdf) · [中文阅读版 PDF](paper/zh/main.pdf) · [中文源码与编译说明](paper/zh/README.md)

[Zenodo (all versions)](https://doi.org/10.5281/zenodo.25146201) | [AI use and verification](AI_DISCLOSURE.md) · [Citation metadata](CITATION.cff)

For every $n\ge6$, an ordered graph avoiding an ordinary non-nested three-matching has at most $2n$ edges, and the same maximum holds for the strong version. Both maxima are attained. Jandhyala proved this result. The paper in this repository gives an alternative proof. In the only case left open by the short- and long-edge estimates, two exterior edges certify a consecutive pair whose merger loses at most two edges. A second induction proves the required three-crossing bound inside the Lean project. The formal comparison is with Jandhyala's specific v2 release. [Paper](paper/main.pdf) · [Jandhyala v2](https://doi.org/10.5281/zenodo.24547648)

| Directory | Contents |
|---|---|
| [paper](paper/main.tex) | English manuscript and build script, plus an illustrated [Chinese reading edition](paper/zh/README.md) added after the Zenodo v1 archive. |
| [lean](lean/README.md) | Audited Lean sources and checks, manifests and a selection of prior evidence. |
| [verification](verification/README.md) | Independent certificate for Lemma 4.1, historical audit outputs and bounded computational checks. |
| [references](references/REFERENCES.bib) | Five bibliographic records and [version-specific attribution notes](references/CITATION_NOTES.md). |
| [supplementary](supplementary/THEOREM_MAP.md) | Paper-to-Lean map, including the 193 indexed declarations. |

## Build the paper

From the repository root, run the command below with Python 3.9+ and pdfLaTeX on PATH. The paper uses standard TeX Live packages. The tested distribution is TinyTeX-1 for Windows, 2026.12.04 (TeX Live 2026, pdfTeX 1.40.29). Build outputs go to a temporary directory; the command copies the finished PDF to the path selected by the reader. The five references are typeset from `paper/references.tex`. The BibTeX database is supplied for reuse. [Pinned TeX distribution](https://github.com/rstudio/tinytex-releases/releases/tag/v2026.12.04)

```sh
python paper/build.py --out rebuilt-paper.pdf
```

For a TeX-only build, change into `paper/` and run `pdflatex -no-shell-escape -halt-on-error main.tex` until references stabilize. The Python helper fixes the build timestamp and runs three passes. Use the same font and package versions for byte-level comparison.

## Verify the Lean result

From the repository root, check the distribution using Python 3.9 or later. The command verifies the file set and SHA-256 values of the 41 listed files and the 12 audited project inputs. The manifest itself is supplied alongside its entries. Keep the strict `lean/` directory free of generated files.

```sh
python -B lean/reproduce.py --verify-only
```

The tested environment is Windows x86-64, Lean 4.19.0 at commit `6caaee842e9495688c1567e78c0e68dbb96942aa` and its bundled Lake 5.0.0-6caaee8. The mathematical library uses the bundled Init and Std libraries. No external Lake packages are required. The command below makes a new working copy, builds the project, checks the public statement and replays the closure. Set `$toolchain` to the extracted Lean 4.19.0 installation. The original distribution guide gives the toolchain download and checksum. [Detailed reproduction instructions](lean/REPRODUCIBILITY.md) · [Official Lean release](https://github.com/leanprover/lean4/releases/tag/v4.19.0)

```powershell
$toolchain = 'C:\tools\lean-4.19.0-windows'
$run = Join-Path ([IO.Path]::GetTempPath()) ('problem16-' + [guid]::NewGuid())
python -B lean/reproduce.py --toolchain "$toolchain" --run-dir "$run"
if ($LASTEXITCODE -ne 0) { throw 'Lean verification failed' }
```

The public declaration `Problem16.maxima_of_capoyleasPach` is available through `import Problem16`. Its only numerical hypothesis is $6\le n$. Its first conjunct supplies a witness and a universal upper bound for strong avoidance and its second supplies both for weak avoidance. The archived empty-kernel replay checked 2,331 reachable declarations. The axiom list is `propext`, `Classical.choice` and `Quot.sound`. [Statement](lean/Problem16/Problem16/MainTheorem.lean#L61) · [Historical replay](verification/audit/logs/replay.log)

## Citation and distribution

To cite the software and accompanying paper archived on 13 December 2026, use Qingkang Geng and DOI [10.5281/zenodo.25146202](https://doi.org/10.5281/zenodo.25146202). The archive corresponds to [commit b8fad88](https://github.com/Eichlier/nonnested-matchings-lean/tree/b8fad88866ed1a1d9e82f6660972177e5a80a6b6). [Citation metadata](CITATION.cff)

The English paper and all Lean sources match the signed manuscript package. The GitHub edition omits machine-specific paths and command lines from logs. The earlier audit ZIP contains the 18 files used for verification, copied verbatim from the original archive. Its digest and the distribution manifest reflect this selection. Historical provenance logs describe the full local archive. [Reproduction and provenance](lean/REPRODUCIBILITY.md)

## Licenses

Copyright (c) 2026 Qingkang Geng. The original Lean and Python code is licensed under the [MIT License](LICENSES/MIT.txt). The paper (PDF and LaTeX) and original written documentation are licensed under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). Third-party material retains its own terms. See [LICENSE](LICENSE) for scope and attribution.
