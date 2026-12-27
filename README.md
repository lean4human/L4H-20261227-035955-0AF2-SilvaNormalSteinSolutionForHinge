# Bounded normal Stein solution for positive-part tests

## Original statement

For \(b\in\mathbb R\) define \(h_b(x)=(x-b)_+\), let \(g\) be standard normal, and set \(f_b(x)=e^{x^2/2}\int_{-\infty}^x(h_b(t)-\mathbb E h_b(g))e^{-t^2/2}\,dt\). For every \(b\), \(f_b\) is bounded on \(\mathbb R\), differentiable everywhere, and satisfies \(f_b'(x)-xf_b(x)=h_b(x)-\mathbb E h_b(g)\) for each real \(x\).

## Source or original work

A. M. Silva gives the formula and its boundedness in the proof of Lemma 1, citing Chen, Goldstein and Shao for the normal Stein solution.

## Definitions and assumptions

The test is the positive part at an arbitrary real threshold. The reference law is the mean-zero variance-one Gaussian.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Appendix A. Rate for independent spin banks

https://arxiv.org/pdf/2612.41042v1

Paper 6b306a561b01c77386ce034d / 9 / appendix-a-rate

SHA-256: 0c7164f58e350175246b81c53e827ea33c42235d04c1dac3e133b43ec326a20c

Appendix A, p. 10, Lemma 1 proof, normal Stein solution

Proof. For \(h(x)=(x-b)_+\), the normal Stein equation and its bounded solution are [11] \[ f'(x)-xf(x)=h(x)-\mathbb E h(g),\qquad f(x)=e^{x^2/2}\int_{-\infty}^x\bigl(h(t)-\mathbb E h(g)\bigr)e^{-t^2/2}\,\mathrm d t . \]
