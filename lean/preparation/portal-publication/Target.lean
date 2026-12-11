import Mathlib

def wishpool_target_prop : Prop :=
  let wordWeight (d k : ℕ) (x : Fin d → ℝ) (w : Fin k → Fin d) : ℝ :=
    Finset.prod Finset.univ (fun t : Fin k => x (w t))
  let realScore (d k : ℕ) (x : Fin d → ℝ)
      (E : Matrix (Fin k → Fin d) (Fin k → Fin d) ℝ) : ℝ :=
    Finset.sum Finset.univ (fun u : Fin k → Fin d =>
      Finset.sum Finset.univ (fun v : Fin k → Fin d =>
        wordWeight d k x u * E u v * wordWeight d k x v))
  let omegaRealPure (d N k : ℕ) : ℝ :=
    sSup {s : ℝ |
      ∃ x : Fin N → Fin d → ℝ,
      ∃ M : Fin N → Matrix (Fin k → Fin d) (Fin k → Fin d) ℝ,
        (∀ i, Finset.sum Finset.univ (fun a : Fin d => (x i a) ^ 2) = 1) ∧
        (∀ i, (M i).PosSemidef) ∧
        Finset.sum Finset.univ M = 1 ∧
        s = Finset.sum Finset.univ (fun i => realScore d k (x i) (M i)) / (N : ℝ)}
  let omegaClassical (d N k : ℕ) : ℝ :=
    sSup {s : ℝ |
      ∃ p : Fin N → Fin d → ℝ,
      ∃ q : (Fin k → Fin d) → Fin N → ℝ,
        (∀ i a, 0 ≤ p i a) ∧
        (∀ i, Finset.sum Finset.univ (p i) = 1) ∧
        (∀ w i, 0 ≤ q w i) ∧
        (∀ w, Finset.sum Finset.univ (q w) = 1) ∧
        s = Finset.sum Finset.univ (fun i =>
          Finset.sum Finset.univ (fun w : Fin k → Fin d =>
            wordWeight d k (p i) w * q w i)) / (N : ℝ)}
  ∀ d : ℕ, 2 < d →
    ∃ C : ℝ, 0 < C ∧
      ∃ K : ℕ, 0 < K ∧
        ∀ k : ℕ, K ≤ k →
          ∀ N : ℕ, Nat.choose (d + k - 1) k ≤ N →
            omegaRealPure d N k ≤ C * omegaClassical d N k
