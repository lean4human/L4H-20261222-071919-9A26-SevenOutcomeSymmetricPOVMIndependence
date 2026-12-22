# Symmetric outer products of rank-one measurements with at most seven outcomes

## Original statement

For a rank-one POVM on the four-dimensional complex space with at most 7 outcomes, if every four outcome vectors span the space, their symmetric outer products are linearly independent over the complex numbers.

## Source or original work

Barnik Bhaumik, Abhijith S, Anil Shaji, Debashis Saha, Self-testing all two-qubit Pauli observables from fully nonlocal correlations, with applications to randomness and entanglement certification, arXiv:2612.30208v1 (December 18, 2026). Page 21, Appendix D, Lemma 1, first assertion and proof through Equation D2.

## Definitions and assumptions

The vectors are nonzero and their Hermitian outer products sum to the identity. Every four distinct vectors span the four-dimensional complex space.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Appendix D. Linear independence of symmetric outer products

https://arxiv.org/pdf/2612.30208v1

Paper 6b29e72fc055d8e48efa9218 / 25 / symmetric-products-appendix

SHA-256: b6700f98594ac4de0658d7f5049e9fe4c9ac5e0fa25c85de978f1338c861e17c

Page 21, Appendix D, Lemma 1, first assertion and proof through Equation D2

Let {n_a}_{a=1}^N be a rank-one POVM on C^4 such that every four of the |n_a⟩ span C^4. Then, linear independence of R_a = |n_a⟩⟨n_a^*| always holds for at most 7 outcomes but for outcomes between 8 and 10, linear independence must be verified for the specific POVM. Similarly, we can show that all q_a’s must be zero and therefore, R_a’s must be linearly independent for 7 outcomes.
