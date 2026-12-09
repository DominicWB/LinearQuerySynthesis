# LinearQuerySynthesis

**Authors of the Lean formalisation:** Dominic W. Berry and Abhishek S. Rawat.

This is the Lean 4 formalisation accompanying *Linear-query unitary synthesis with a classically computable Boolean oracle*, by Dominic W. Berry, Abhishek S. Rawat, Sophia Simon and Guang Hao Low.

Given a sufficiently accurate dense approximation to an $n$-qubit unitary, the deterministic compiler writes a Boolean circuit for its oracle. A quantum circuit that is independent of the target uses this oracle to implement the unitary with $\mathcal{O}(n)$ queries. The formalisation connects the oracle bit read by the quantum circuit to the gate list written by the classical compiler.

At fixed accuracy, writing $N=2^n$, the Boolean circuit has $\mathcal{O}(N^3 n^2)$ gates. Evaluating the list at one address takes $\mathcal{O}(N^3 n^3)$ bit operations; generating and writing it takes $\mathcal{O}(N^3 n^4)$ bit operations once per target.

The [formalisation guide](docs/FORMALISATION.md) maps the paper's results to Lean declarations and explains their hypotheses and cost models. It also describes which parts of the optional randomised construction in Appendix J have been formalised.

Lean 4.35.0 · Mathlib v4.35.0 · [Apache License 2.0](LICENSE)
