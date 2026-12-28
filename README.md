# Asymptotic Daykin–Häggkvist conjecture

Work in progress on Lean 4.37.0. No verification claim until the build and audit pass.

- BKLOT/ adapts Juan Pablo Traverso Gianini's [transfer and Latin square proofs](https://github.com/jtraverso/triangle-decompositions-tripartite/tree/fd5c713e00cc03454878cdfc3acd8a7c9b0c19de) under Apache 2.0. See LICENSE and BKLOT/Vendor/README.md for provenance. The old numerical corollaries are omitted.
- Endpoint.lean and Tripartite/ are from Qingyong Liu's [fractional result](https://github.com/thriller1982/fractional-tripartite-triangles/tree/143abeeaf404d648f5042873fc60a5ff00c09ccd/Lean), CC BY 4.0 (LICENSE-Liu).
- The integration is developed with OpenAI Codex. The goal is completion for all sufficiently large orders with fixed positive slack below 1/4.
