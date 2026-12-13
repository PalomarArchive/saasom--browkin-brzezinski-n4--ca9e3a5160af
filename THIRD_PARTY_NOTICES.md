# Sources and adaptations

The 850 Lean modules under `OAI/` come from [OpenAI Math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI), revision `0a7d702ba75db81ba09de7600adeefcd637588c1`. Their Apache-2.0 license text is reproduced in [LICENSE](LICENSE). Original source annotations have been retained.

828 modules are byte-identical to the pinned sources. The remaining 22 carry prominent notices describing their adaptation to Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Paths below are relative to `OAI/NumberTheory`.

| Module | Change |
|---|---|
| ABC/Count/Main | Import the finite-dimensional kernel lemma explicitly. |
| Transcendence/Arith/Local/Action | Use the renamed existence theorem for primitive roots. |
| Transcendence/Arith/Local/Basic | Express the valuation embedding through the rank-at-most-one homomorphism. |
| Transcendence/Arith/Place/Approx | Use the multiplicative map law for fractional ideals. |
| Transcendence/Arith/Place/Defs | Use the available finite generation instance. |
| Transcendence/Arith/Place/Value | Apply the log of an exponential directly. |
| Transcendence/Arith/Scl/Rules | Remove two redundant tactic calls. |
| Transcendence/Eff/Polynomial | Import the private body of the polynomial coefficient list for unfolding. |
| Transcendence/Geo/Spectral/Basic | Import the topology wrapper explicitly. |
| Transcendence/Schanuel/CAT/Basic | Use the renamed unit interval subtraction bound. |
| Transcendence/Schanuel/TensorHeight/FiniteGeneration | Extract a generating set with the submonoid equivalence. |
| Transcendence/Schanuel/TensorHeight/Weights | Use the same equivalence in both directions. |
| Transcendence/Shared/Batcher | Derive the XOR cancellation identities by associativity. |
| Transcendence/Shared/EffectiveNull/Linear | Move the module header before the original attribution. |
| Transcendence/Shared/LinearNormalization | Move the module header before the original attribution. |
| Transcendence/Shared/Rank | Use the renamed row independence theorem. |
| Transcendence/Shared/SpecCycle | Import the characteristic polynomial base change theorem explicitly. |
| Transcendence/Shared/SpectralBooks/Kernel | Update the finite support lemma name. |
| Transcendence/Tensor/Diagonal/HostCargo | Use the current lexicographic order import and import finite maxima. |
| Vojta/Unbounded/Four/FunctionField/RiemannSpace | Update the strict inclusion witness lemma. |
| Vojta/Unbounded/LinearForms/Encoding/SmallGenerators | Use the renamed row independence criterion. |
| Vojta/Unbounded/LinearForms/Encoding/TaylorCoefficients | Use the renamed column independence criterion. |

The twelve edits marked “Effective Roth port” are retained from the previous Lean 4.35 port.
The ten edits marked “Browkin–Brzeziński port” are specific to this closure.
All original copyright and adaptation notices remain in the files.

The upper bound uses the four-term exceptional locus in
[MinimalException.lean](OAI/NumberTheory/Vojta/Unbounded/Four/MinimalException.lean).
See [the proof account](README.md) and [source metadata](formalization.yaml) for
the division between imported results and the integer, geometric and sharpness arguments.
