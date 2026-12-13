# AI assistance in the research and preparation of this work

**A Vertex-Merging Proof of the Non-Nested Three-Matching Bound in Lean 4**

**Sole author**  Qingkang Geng

This disclosure covers the project records available through 12 December 2026. The author set the research objective, requested checks of both avoidance classes, directed the successive reviews and selected an alternative proof with a Lean formalization as the focus of the paper. The project used AI assistance in mathematical reasoning, implementation, checking and writing. The author is responsible for the work and for decisions about its dissemination.

## Contributions documented in the project records

**ChatGPT.** Early work organized the literature and definitions, including the distinction between ordinary and strong non-nesting. In proof exploration, ChatGPT developed a candidate argument that successively merges consecutive vertices between the two short-edge runs. It used exterior edges to bound the number of common neighbors and explained how to lift a forbidden matching from the quotient. A subsequent review proposed the shorter one-step induction. The final manuscript uses a five-vertex base case. ChatGPT also assisted in reviewing the Lean development, comparing the English draft with the declaration map and preparing the earlier manuscript and proof notes.

**Claude.** Claude contributed preliminary analysis and a mathematical review of the manuscript. Its report discussed the five ordinary and four strong patterns, the hypotheses of Lemma 4.1, the choice of the merged pair, and the two marked subgraphs in Proposition 5.2. It reported bounded computational checks and raised questions about attribution and the scope of the contribution. The report's assessment of formal coverage was based on the mapping materials available to it. Its computational observations are attributed to that report.

**Codex.** Codex assisted with exploratory computations, writing and testing Lean code, developing verification programs, checking the dependency closure of the main theorem and reproducing the build. It helped produce the separate proof of the three-exclusion version of Lemma 4.1, compare the released theorem with Jandhyala's tagged interface, and reconcile review comments. It also assisted with literature checks, drafting and revising the English arguments, LaTeX conversion, PDF checks, packaging, and preparation of this disclosure.

**Gemini.** The recorded Gemini review examined the written proof, reported finite checks and drew attention to Jandhyala's preprint and its implications for attribution. The review explicitly reported that it could not inspect the archived Lean sources or execute Lean in its environment. Its comments on formal verification relied on the earlier reports available to it.

## Evidence and scope

The numerical extremal result is attributed to Jandhyala. The paper presents an alternative proof and a formalization. The research record does not establish who first conceived each individual step or support a numerical division of credit. AI-assisted reviews describe internal checks and carry no claim of external peer review. [Prior work](https://doi.org/10.5281/zenodo.24547648) · [Source notes](references/CITATION_NOTES.md)

Finite tests cover only the cases and parameter ranges recorded with the programs. The mathematical argument and the Lean proof address the general statement. Lean checks the formal proposition. The match between its definitions and the mathematical problem also requires the interpretive argument in the paper. The released theorem uses strong avoidance in the local merge step. The separate certificate proves the weaker premise stated in Lemma 4.1 and is outside the main theorem's dependency closure. [Declaration map](supplementary/THEOREM_MAP.md) · [Certificate and computational checks](verification/README.md) · [Archived kernel replay](verification/audit/logs/replay.log)

The tool descriptions reflect documented activities. They do not certify that every suggestion was adopted or that the author personally reran each computation. Model identifiers, individual prompts and unrecorded tasks have not been inferred.
