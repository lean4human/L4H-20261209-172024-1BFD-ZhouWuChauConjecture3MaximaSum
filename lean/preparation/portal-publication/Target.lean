import Mathlib

open scoped BigOperators

noncomputable def zhouWuChauInner {d : ℕ} (u v : Fin d → ℂ) : ℂ :=
  ∑ k : Fin d, star (u k) * v k

/-- The labeled vectors of a rank-one projective measurement on `ℂ^d`. -/
structure ZhouWuChauBasis (d : ℕ) where
  vec : Fin d → Fin d → ℂ
  orthonormal : ∀ i j, zhouWuChauInner (vec i) (vec j) = if i = j then 1 else 0

noncomputable def zhouWuChauOverlapSq {d : ℕ} (u v : Fin d → ℂ) : ℝ :=
  Complex.normSq (zhouWuChauInner u v)

/-- Equation (50), with the labeled worst-case error from equation (18). -/
noncomputable def zhouWuChauError {d : ℕ} (A B : ZhouWuChauBasis d) : ℝ :=
  ⨅ σ : Equiv.Perm (Fin d),
    ⨆ i : Fin d, Real.sqrt (1 - zhouWuChauOverlapSq (A.vec i) (B.vec (σ i)))

/-- Equation (19), maximizing the absolute change in one outcome over pure states. -/
noncomputable def zhouWuChauDisturbance {d : ℕ} (A B : ZhouWuChauBasis d) : ℝ :=
  ⨆ ψ : {v : Fin d → ℂ // (∑ k : Fin d, Complex.normSq (v k)) = 1},
    ⨆ i : Fin d,
      |zhouWuChauOverlapSq (B.vec i) ψ.1 -
        ∑ j : Fin d, zhouWuChauOverlapSq (A.vec j) ψ.1 *
          zhouWuChauOverlapSq (B.vec i) (A.vec j)|

/-- Zhou, Wu and Chau, Conjecture 3, equations (51) and (53), arXiv:1509.03812v1. -/
def wishpool_target_prop : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ A A' B : ZhouWuChauBasis d,
    min (zhouWuChauError A B) (zhouWuChauDisturbance A B) ≤
      zhouWuChauError A A' + zhouWuChauDisturbance A' B
