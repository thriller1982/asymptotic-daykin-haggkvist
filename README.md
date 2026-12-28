# Asymptotic Daykin–Häggkvist conjecture

For every fixed ε > 0 and all sufficiently large n, a partial Latin square of
order n with at most (1/4 − ε)n entries per row, column and symbol extends
to a Latin square. No claim is made at equality.

[Zenodo v1.0.0](https://doi.org/10.5281/zenodo.25702999) · [Verification report](https://github.com/thriller1982/asymptotic-daykin-haggkvist/releases/tag/v1.0.0)

## Proof structure

1. [Endpoint.lean](Endpoint.lean) supplies fractional weights at minimum
   partite degree 3n/4, including equality, for every balanced triangle-divisible
   tripartite graph.
2. [Bridge.lean](Bridge.lean) enumerates each part by Fin n, matches the local
   degree conditions and pushes weights onto unordered triangles.
   Each edge equation reduces to a line sum in the fractional theorem.
3. [Solution.lean](Solution.lean) applies the transfer at δ = 3/4 to get
   `Daykin.integral` at minimum partite degree (3/4 + ε)n. It then applies
   the partial Latin square reduction to get `Daykin.asymptotic_daykin_haggkvist`.

The statements correspond to page 1 of [Liu's preprint](https://doi.org/10.5281/zenodo.25649775)
and use Corollaries 1.6 and 3.2 of [Barber, Kühn, Lo, Osthus and Taylor](https://arxiv.org/abs/1603.01043)
for triangles. See the GitHub Actions run for each revision's verification status.
Automated checks do not constitute peer review or Palomar registration.

## Reproduce

Use Lean 4.37.0 and the committed Lake manifest.

```sh
lake exe cache get
python3 check.py
lake build Challenge Solution
lake env lean Audit.lean > audit.log
python3 check.py audit.log
```

[Challenge.lean](Challenge.lean) has two intentional statement placeholders
and imports only Mathlib. The proof does not import the challenge.

## Acknowledgements

I thank Ben Barber, Daniela Kühn, Allan Lo, Deryk Osthus and Amelia Taylor (BKLOT) for the transfer theorem and the reduction to partial Latin square completion. I thank Juan Pablo Traverso Gianini for formalizing the tripartite transfer and the Latin square reduction in Lean.

## Provenance and licenses

- Endpoint.lean (originally Solution.lean) and Tripartite/ are from
  [Qingyong Liu, v1.2.0](https://github.com/thriller1982/fractional-tripartite-triangles/tree/143abeeaf404d648f5042873fc60a5ff00c09ccd/Lean),
  © 2026 Qingyong Liu, CC BY 4.0. See [LICENSE-Liu](LICENSE-Liu).
- BKLOT/ and the definitions in Challenge.lean and Solution.lean adapt
  [Juan Pablo Traverso Gianini's Lean development](https://github.com/jtraverso/triangle-decompositions-tripartite/tree/fd5c713e00cc03454878cdfc3acd8a7c9b0c19de),
  © 2026 Juan Pablo Traverso Gianini, Apache 2.0. See [LICENSE](LICENSE) and
  [upstream vendor notes](BKLOT/Vendor/README.md). The port keeps the general
  transfer and Latin reduction. It extracts shared definitions in BKLOT/Basic.lean
  and drops the application to the earlier numerical bound.
- The integration uses Apache 2.0. OpenAI Codex developed the bridge, port,
  proof assembly and verification scripts at Qingyong Liu’s request. The
  upstream repositories describe their respective uses of AI.
