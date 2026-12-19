# A quadratic witness for Sun's totient problem · MO 303516

For every $m>6$ there is a positive $n<m^2$ for which $m+n$ divides $\varphi(m)\varphi(n)$. The [Left to Solve problem](https://lefttosolve.com/p/mo-303516) asks only for existence. The only positive exceptions to existence are $1,2,4,6$.

* [Proof guide](PROOF.en.md) and [acknowledgments](CREDITS.md)
* [Statement and axiom audit](SunAudit.lean)
* [Conclusion](SunProof/Result.lean) and [classification](SunProof/Boundary.lean)
* [Recorded clean build and replay result](reports/axioms.txt)
* [Proof of the four steps of the proposed reduction](StepAudit.lean)

## Reproduction from this compact source distribution

The two finite separation certificates account for almost all of the original 34 MiB of Lean source. To keep the distribution small, this version supplies generators for the numerical hints. All resulting assertions are proved by Lean. Python and FLINT are outside the trust boundary. The [manifest](LEAN-SHA256) pins the exact 101 Lean modules from the audited local build, normalizing CRLF to LF. No data downloads are required for the generators.

From a fresh copy of this directory, with Python 3.13, Lean 4.33.1 and Lake available, run the following. A local Python environment is recommended.

~~~sh
python -m pip install python-flint==0.9.0
python generate.py
lake update
lake exe cache get
lake env python -I -B verify.py --fresh
~~~

The first step after installation takes time. The two generated directories are SunProof/Middle and SunProof/Wide. The verification command rebuilds the project from source and runs a fresh kernel replay. The original proof uses the standard three axioms only. The Mathlib revision is pinned in the Lake file. To check an already generated tree, run the following.

~~~sh
python generate.py --check
~~~

The additional check below composes the four step proofs and the reduction. It states the target type explicitly, avoiding any import of an unproved statement. It is independent of the entry point above.

~~~sh
lake build SunAudit
lake env lean StepAudit.lean
~~~

The audit records local verification. The platform's merge and novelty review are separate. The submitted work is licensed under [Apache-2.0](licenses/open-math-agents/LICENSE). See the [port details](AbcResearch/SOURCE.md) and [credits](CREDITS.md) for the prior work and sources.
