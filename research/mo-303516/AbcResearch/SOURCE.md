# Source and compatibility port

The seven Lean files in this directory were taken from [Miyamoto-Renya/ABC-RESEARCH](https://github.com/Miyamoto-Renya/ABC-RESEARCH). They retain the upstream Apache 2.0 license in [LICENSE](LICENSE) and the original mathematical commentary. Credit for the underlying explicit p-adic estimate and its upstream formalization belongs to that project.

The local proof uses `AbcResearch.linear_padic_n_log_baker` through [BakerUse.lean](../SunProof/BakerUse.lean). Only this estimate and its dependencies are needed. This work makes no claim about the other theorems or overall research program of that repository.

The upstream toolchain was Lean v4.37.0-rc1. The port targets Lean v4.33.1 and the Mathlib version in [lakefile.toml](../lakefile.toml). Changes include the use of `padicValNat` for natural-number valuations, support lemmas for divisibility and absolute values, changes in real exponential and product lemmas, a direct central binomial coefficient bound, and local proof adjustments. The blanket Mathlib import has been replaced by a shared list of imports in `Core/BesicovitchAndHermite.lean` to reduce memory use. Each modified Lean file has a header identifying this adaptation. The files are compiled from source as part of this proof.

[port.patch](port.patch) is the unified diff from the fetched texts to these seven files. [upstream.sha256](upstream.sha256) records those texts with UTF-8 encoding, LF line endings, trailing whitespace at the end of the file removed and a final newline. The paths are relative to the project root. These are content digests, without a claim about an unrecorded Git revision.

Five upstream documentation paragraphs mention admissions or custom axioms to describe their absence. They are comments. See the axiom audit in [SunAudit.lean](../SunAudit.lean).
