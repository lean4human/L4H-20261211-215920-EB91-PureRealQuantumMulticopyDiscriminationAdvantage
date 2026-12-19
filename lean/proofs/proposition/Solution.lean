import Target

open Finset Matrix
open scoped MatrixOrder

abbrev MCWord (d k : ℕ) := Fin k → Fin d
abbrev MCEffect (d k : ℕ) := Matrix (MCWord d k) (MCWord d k) ℝ

variable {d N k : ℕ}

noncomputable def mcWord (x : Fin d → ℝ) (w : MCWord d k) : ℝ := ∏ i, x (w i)

def mcTail (w : MCWord d (k+1)) : MCWord d k := fun j => w j.succ

lemma mcWord_head (x : Fin d → ℝ) (w : MCWord d (k+1)) :
    mcWord x w = x (w 0) * mcWord x (mcTail w) := by
  exact Fin.prod_univ_succ _

lemma mcSplit (F : MCWord d (k+1) → ℝ) :
    ∑ w, F w = ∑ a : Fin d, ∑ w : MCWord d k, F (Fin.cons a w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Fin d)) F, Fintype.sum_prod_type]
  rfl

@[simp] lemma mcTail_cons (a : Fin d) (w : MCWord d k) :
    mcTail (Fin.cons a w) = w := by
  funext i
  simp [mcTail]

lemma mcMass (x : Fin d → ℝ) (n : ℕ) :
    ∑ w : MCWord d n, mcWord x w = (∑ a, x a)^n := by
  induction n with
  | zero => simp [mcWord]
  | succ n ih =>
    rw [mcSplit, pow_succ']
    simp only [mcWord_head, Fin.cons_zero, mcTail_cons, ← Finset.mul_sum, ih, ← Finset.sum_mul]

lemma mcSquare (x : Fin d → ℝ) (w : MCWord d k) :
    (mcWord x w)^2 = mcWord (fun a => x a ^ 2) w := by
  simp [mcWord, Finset.prod_pow]

noncomputable def mcPerp (c : Fin d → ℝ) (a b : Fin d) :=
  (if a = b then (1:ℝ) else 0) - c a * c b

lemma mcPerp_sum {c : Fin d → ℝ} (hc : ∑ b, c b ^ 2 = 1) (a : Fin d) :
    (∑ b, c b * mcPerp c a b) = 0 ∧ ∑ b, mcPerp c a b ^ 2 ≤ 1 := by
  have h1 : (∑ b, c b * mcPerp c a b) = 0 := by
    simp only [mcPerp, mul_sub, Finset.sum_sub_distrib]
    simp_rw [show ∀ b, c b * (c a * c b) = c a * c b ^ 2 by intro b; ring]
    simp [← Finset.mul_sum, hc]
  refine ⟨h1, ?_⟩
  have he : (∑ b, mcPerp c a b ^ 2) = mcPerp c a a - c a * ∑ b, c b * mcPerp c a b := by
    conv => lhs; arg 2; ext b; rw [sq]; lhs; unfold mcPerp
    simp [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [he, h1]
  simp [mcPerp, mul_self_nonneg]

-- Insert the l projected basis vectors in order among n-l copies of c.
-- Orthogonality in the first slot gives a Pascal recursion for the squared norm.
noncomputable def mcAtom (c : Fin d → ℝ) :
    (n l : ℕ) → MCWord d l → MCWord d n → ℝ
  | 0, l, _, _ => if l = 0 then 1 else 0
  | n+1, 0, j, w => c (w 0) * mcAtom c n 0 j (mcTail w)
  | n+1, l+1, j, w =>
      c (w 0) * mcAtom c n (l+1) j (mcTail w) +
      mcPerp c (j 0) (w 0) * mcAtom c n l (mcTail j) (mcTail w)

lemma mcPythagoras {c : Fin d → ℝ} (hc : ∑ b, c b ^ 2 = 1) (a : Fin d) (u v : ℝ) :
    ∑ b, (c b*u + mcPerp c a b*v)^2 ≤ u^2 + v^2 := by
  have h (b : Fin d) : (c b*u + mcPerp c a b*v)^2 =
      c b^2 * u^2 + c b * mcPerp c a b * (2*u*v) + mcPerp c a b ^ 2 * v^2 := by ring
  obtain ⟨ho,hl⟩ := mcPerp_sum hc a
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul, hc, ho, one_mul, zero_mul, add_zero]
  gcongr
  exact mul_le_of_le_one_left (sq_nonneg _) hl

lemma mcNorm {c : Fin d → ℝ} (hc : ∑ b, c b ^ 2 = 1)
    (n l : ℕ) (j : MCWord d l) :
    ∑ w, mcAtom c n l j w ^ 2 ≤ (n.choose l : ℝ) := by
  induction n generalizing l with
  | zero => cases l <;> simp [mcAtom]
  | succ n ih =>
    rw [mcSplit, Finset.sum_comm]
    cases l with
    | zero =>
      simp only [mcAtom, Fin.cons_zero, mcTail_cons, mul_pow, ← Finset.sum_mul, hc, one_mul]
      simpa using ih 0 j
    | succ l =>
      simp only [mcAtom, Fin.cons_zero, mcTail_cons]
      refine le_trans (Finset.sum_le_sum (fun w _ => mcPythagoras hc (j 0)
        (mcAtom c n (l+1) j w) (mcAtom c n l (mcTail j) w))) ?_
      rw [Finset.sum_add_distrib, Nat.choose_succ_succ, Nat.cast_add, add_comm]
      exact add_le_add (ih l (mcTail j)) (ih (l+1) j)

noncomputable def mcLayer (c h : Fin d → ℝ) (n l : ℕ) (w : MCWord d n) :=
  ∑ j : MCWord d l, mcWord h j * mcAtom c n l j w

lemma mcLayer_succ (c h : Fin d → ℝ) (w : MCWord d (k+1)) (l : ℕ) :
    mcLayer c h (k+1) (l+1) w =
    c (w 0) * mcLayer c h k (l+1) (mcTail w) +
    (∑ a, h a * mcPerp c a (w 0)) * mcLayer c h k l (mcTail w) := by
  unfold mcLayer
  simp only [mcAtom, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [mcSplit, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mcWord_head, Fin.cons_zero, mcTail_cons]
    ring

lemma mcLayer_zero {c : Fin d → ℝ} (hc : ∑ a, c a ^ 2 = 1)
    (h : Fin d → ℝ) (n : ℕ) (w : MCWord d n) : mcLayer c h n (n+1) w = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have g := mcNorm hc n (n+1) j
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero] at g
  have hw := (Finset.single_le_sum (f := fun t => mcAtom c n (n+1) j t ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ w)).trans g
  rw [show mcAtom c n (n+1) j w = 0 by nlinarith, mul_zero]

lemma mcExpand {c : Fin d → ℝ} (hc : ∑ a, c a ^ 2 = 1)
    (h x : Fin d → ℝ) (r : ℝ) (hx : ∀ i, r * c i + ∑ a, h a * mcPerp c a i = x i)
    (n : ℕ) (w : MCWord d n) :
    ∑ l ∈ range (n+1), r^(n-l) * mcLayer c h n l w = mcWord x w := by
  induction n with
  | zero => simp [mcWord, mcLayer, mcAtom]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [mcLayer_succ, Nat.succ_sub_succ_eq_sub, mul_add, Finset.sum_add_distrib]
    have hz : mcLayer c h (n+1) 0 w = c (w 0) * mcLayer c h n 0 (mcTail w) := by
      simp [mcLayer, mcAtom, mcWord]
    have hf : (∑ l ∈ range (n+1), r^(n-l) * (c (w 0) * mcLayer c h n (l+1) (mcTail w))) =
        r * c (w 0) * ∑ l ∈ range n, r^(n-(l+1)) * mcLayer c h n (l+1) (mcTail w) := by
      rw [Finset.sum_range_succ, mcLayer_zero hc, mul_zero, mul_zero, add_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.mem_range] at hl
      rw [show n-l=n-(l+1)+1 by omega, pow_succ]
      ring
    have he : (∑ l ∈ range (n+1),
        r^(n-l) * ((∑ a, h a * mcPerp c a (w 0)) * mcLayer c h n l (mcTail w))) =
        (∑ a, h a * mcPerp c a (w 0)) * mcWord x (mcTail w) := by
      rw [← ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    have ht := ih (mcTail w)
    rw [Finset.sum_range_succ'] at ht
    rw [hf, he, hz, mcWord_head, ← hx, ← ht, Nat.sub_zero, Nat.sub_zero, pow_succ]
    ring

noncomputable def mcAlpha (c x : Fin d → ℝ) := ∑ a, x a * c a

lemma mcDecomp {c x : Fin d → ℝ} (hc : ∑ a, c a ^ 2 = 1) (hx : ∑ a, x a ^ 2 = 1)
    (h : Fin d → ℝ) (hh : ∀ a, h a = x a - c a) :
    (mcAlpha c x)^2 ≤ 1 ∧
    ∀ i, mcAlpha c x * c i + ∑ a, h a * mcPerp c a i = x i := by
  constructor
  · simpa [mcAlpha, hx, hc] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x c
  intro i
  have g : ∑ a, h a * c a = mcAlpha c x - 1 := by
    simp only [hh, sub_mul, Finset.sum_sub_distrib, mcAlpha, ← pow_two, hc]
  simp only [mcPerp, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, g]
  simp [hh]
  ring

abbrev MCIndex (d k : ℕ) := Σ l : Fin (k+1), MCWord d l.val

-- The d^l atoms in layer l each have squared norm at most choose(k,l).
-- Dividing by this weight makes their total contribution at most 2^(-l).
noncomputable def mcWeight (d k l : ℕ) : ℝ := (2*(d:ℝ))^l * (k.choose l : ℝ)

lemma mcWeight_pos (hd : 0 < d) (l : Fin (k+1)) : 0 < mcWeight d k l.val := by
  have he := Nat.choose_pos (Nat.le_of_lt_succ l.isLt)
  unfold mcWeight
  positivity

noncomputable def mcVector (c : Fin d → ℝ) (j : MCIndex d k) :=
  mcAtom c k j.1.val j.2

noncomputable def mcCoef (r : ℝ) (h : Fin d → ℝ) (j : MCIndex d k) :=
  r^(k-j.1.val) * mcWord h j.2

lemma mcRepresentation {c x : Fin d → ℝ} (hc : ∑ a, c a ^ 2 = 1) (hx : ∑ a, x a ^ 2 = 1)
    (w : MCWord d k) :
    mcWord x w = ∑ j : MCIndex d k, mcCoef (mcAlpha c x) (x-c) j * mcVector c j w := by
  rw [Fintype.sum_sigma]
  have hd := (mcDecomp hc hx (x-c) (fun _ => rfl)).2
  rw [← mcExpand hc _ _ _ hd k w, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro l _
  simp only [mcCoef, mcVector, mcLayer, Finset.mul_sum, mul_assoc]

lemma mcCoef_bound {c x : Fin d → ℝ} (hc : ∑ a, c a ^ 2 = 1) (hx : ∑ a, x a ^ 2 = 1)
    (hcap : (k:ℝ) * ∑ a, (x a-c a)^2 ≤ 2*d) :
    ∑ j : MCIndex d k, mcWeight d k j.1.val * (mcCoef (mcAlpha c x) (x-c) j)^2
      ≤ Real.exp (4*(d:ℝ)^2) := by
  let z := 2*(d:ℝ) * ∑ a, (x a-c a)^2
  let r := mcAlpha c x
  have hr : r^2 ≤ 1 := (mcDecomp hc hx (x-c) (fun _ => rfl)).1
  have hz : 0 ≤ z := by unfold z; positivity
  calc
    _ = (z+r^2)^k := by
      rw [Fintype.sum_sigma, add_pow, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro l _
      simp only [mcCoef, mul_pow, mcSquare, ← Finset.mul_sum, mcMass, Pi.sub_apply]
      unfold z r mcWeight
      rw [mul_pow]
      ring
    _ ≤ (Real.exp z)^k := pow_le_pow_left₀ (by positivity)
      ((add_le_add le_rfl hr).trans (Real.add_one_le_exp z)) k
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      unfold z
      linarith only [mul_le_mul_of_nonneg_left hcap (by positivity : 0 ≤ 2*(d:ℝ))]

noncomputable def mcScore {W : Type} [Fintype W] (M : Matrix W W ℝ) (v : W → ℝ) :=
  ∑ i, ∑ j, v i * M i j * v j

lemma mcScore_eq {W : Type} [Fintype W] (M : Matrix W W ℝ) (v : W → ℝ) :
    mcScore M v = v ⬝ᵥ (M *ᵥ v) := by
  simp [mcScore, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

lemma mcScore_sq {W : Type} [Fintype W] (M : Matrix W W ℝ) (hM : M.PosSemidef) :
    ∃ R : Matrix W W ℝ, ∀ v : W → ℝ, mcScore M v = ∑ w, (∑ a, R w a * v a)^2 := by
  classical
  let R := CFC.sqrt M
  have hR : Rᵀ = R := by
    have hs : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
    simpa using hs
  have he : Rᵀ * R = M := by rw [hR]; exact CFC.sqrt_mul_sqrt_self M hM.nonneg
  refine ⟨R, fun v => ?_⟩
  rw [mcScore_eq, ← he, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, Matrix.mulVec, sq]

lemma mcScore_pos {W : Type} [Fintype W] {M : Matrix W W ℝ} (hM : M.PosSemidef) (v : W → ℝ) :
    0 ≤ mcScore M v := by
  obtain ⟨_,h⟩ := mcScore_sq M hM
  rw [h]
  positivity

lemma mcWeighted {I : Type} [Fintype I] (a b t : I → ℝ) (ht : ∀ i, 0 < t i) :
    (∑ i, a i*b i)^2 ≤ (∑ i, t i * (a i)^2) * ∑ i, (b i)^2 / t i := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (t i) * a i) (fun i => b i / Real.sqrt (t i))
  have h₁ (i : I) : Real.sqrt (t i)*a i*(b i/Real.sqrt (t i)) = a i*b i := by
    have hpos := Real.sqrt_pos.mpr (ht i)
    field_simp
  simpa only [h₁, mul_pow, div_pow, Real.sq_sqrt (ht _).le] using h

lemma mcScore_bound {I W : Type} [Fintype I] [Fintype W]
    (M : Matrix W W ℝ) (hM : M.PosSemidef) (v : W → ℝ)
    (V : I → W → ℝ) (a t : I → ℝ) (ht : ∀ i, 0 < t i)
    (hv : ∀ w, v w = ∑ i, a i * V i w) :
    mcScore M v ≤ (∑ i, t i * (a i)^2) * ∑ i, mcScore M (V i) / t i := by
  obtain ⟨R,hR⟩ := mcScore_sq M hM
  simp only [hR, Finset.sum_div]
  rw [Finset.sum_comm (s := Finset.univ (α := I)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  have hd : ∑ j, R w j * v j = ∑ i, a i * ∑ j, R w j * V i j := by
    simp only [hv, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hd]
  exact mcWeighted _ _ _ ht

noncomputable def mcBudget (c : Fin d → ℝ) (M : MCEffect d k) :=
  ∑ j : MCIndex d k, mcScore M (mcVector c j) / mcWeight d k j.1.val

lemma mcBudget_pos (hd : 0 < d) (c : Fin d → ℝ) {M : MCEffect d k} (hM : M.PosSemidef) :
    0 ≤ mcBudget c M := by
  exact Finset.sum_nonneg (fun j _ => div_nonneg (mcScore_pos hM _) (mcWeight_pos hd j.1).le)

lemma mcLocal (hd : 0 < d) {c x : Fin d → ℝ} (hc : ∑ a, c a ^ 2 = 1)
    (hx : ∑ a, x a ^ 2 = 1) (hcap : (k:ℝ) * ∑ a, (x a-c a)^2 ≤ 2*d)
    {M : MCEffect d k} (hM : M.PosSemidef) :
    mcScore M (mcWord x) ≤ Real.exp (4*(d:ℝ)^2) * mcBudget c M := by
  refine (mcScore_bound M hM _ (mcVector c) (mcCoef (mcAlpha c x) (x-c))
    (fun j => mcWeight d k j.1.val) (fun j => mcWeight_pos hd j.1)
    (mcRepresentation hc hx)).trans ?_
  exact mul_le_mul_of_nonneg_right (mcCoef_bound hc hx hcap) (mcBudget_pos hd c hM)

lemma mcScore_total (M : Fin N → MCEffect d k) (hm : ∑ i, M i = 1)
    (v : MCWord d k → ℝ) : ∑ i, mcScore (M i) v = ∑ w, v w ^ 2 := by
  have h : ∑ i, mcScore (M i) v = mcScore (∑ i, M i) v := by
    simp only [mcScore_eq, Matrix.sum_mulVec, dotProduct_sum]
  rw [h, hm, mcScore_eq, Matrix.one_mulVec]
  simp [dotProduct, sq]

lemma mcGeo (n : ℕ) : ∑ l ∈ range n, (1/2:ℝ)^l ≤ 2 := by
  have g := geom_sum_mul (1/2:ℝ) n
  linarith [show 0 ≤ (1/2:ℝ)^n by positivity]

lemma mcTotal (hd : 0 < d) {c : Fin d → ℝ} (hc : ∑ b, c b ^ 2 = 1)
    (M : Fin N → MCEffect d k) (hm : ∑ i, M i = 1) : ∑ i, mcBudget c (M i) ≤ 2 := by
  unfold mcBudget
  rw [Finset.sum_comm]
  simp only [← Finset.sum_div, mcScore_total M hm, Fintype.sum_sigma]
  refine le_trans ?_ (mcGeo (k+1))
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro l _
  have hp : 0 < (k.choose l.val : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ l.isLt)
  calc
    _ ≤ ∑ _ : MCWord d l.val, (k.choose l.val:ℝ) / mcWeight d k l.val := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro j _
      exact div_le_div_of_nonneg_right (mcNorm hc _ _ j) (mcWeight_pos hd l).le
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, mcWeight, mul_pow, div_pow, one_pow]
      have hd' : (0:ℝ) < d := by positivity
      field_simp

-- The count of a fixed symbol has the binomial first moment and variance.
noncomputable def mcCount (a : Fin d) (w : MCWord d k) : ℝ :=
  ∑ t, if w t = a then 1 else 0

lemma mcCount_cons (a b : Fin d) (w : MCWord d k) :
    mcCount a (Fin.cons b w) = (if b = a then 1 else 0) + mcCount a w := by
  unfold mcCount
  rw [Fin.sum_univ_succ]
  simp

lemma mcDistribution {p : Fin d → ℝ} (hp : ∑ a, p a = 1) (n : ℕ) :
    ∑ w : MCWord d n, mcWord p w = 1 := by rw [mcMass, hp, one_pow]

lemma mcMoments {p : Fin d → ℝ} (hp : ∑ a, p a = 1) (a : Fin d) (n : ℕ) :
    (∑ w : MCWord d n, mcWord p w * (mcCount a w - n*p a)) = 0 ∧
    (∑ w : MCWord d n, mcWord p w * (mcCount a w - n*p a)^2) = n*p a*(1-p a) := by
  induction n with
  | zero => simp [mcCount]
  | succ n ih =>
    let z (b : Fin d) : ℝ := (if b=a then 1 else 0) - p a
    let y (w : MCWord d n) := mcCount a w - n*p a
    have step (b : Fin d) (w : MCWord d n) :
        mcCount a (Fin.cons b w) - ((n+1:ℕ):ℝ)*p a = z b + y w := by
      rw [mcCount_cons, Nat.cast_add, Nat.cast_one]
      unfold z y
      ring
    have h1 (b : Fin d) : (∑ w : MCWord d n, p b * mcWord p w * (z b + y w)) =
        p b*z b := by
      simp only [mul_add, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
        ← Finset.sum_mul, mcDistribution hp, y, ih.1]
      ring
    have h2 (b : Fin d) : (∑ w : MCWord d n, p b * mcWord p w * (z b + y w)^2) =
        p b * (z b)^2 + p b * (n*p a*(1-p a)) := by
      have he (w : MCWord d n) : p b * mcWord p w * (z b + y w)^2 =
          (p b * z b^2) * mcWord p w + (2*p b*z b) * (mcWord p w * y w) +
          p b * (mcWord p w * y w^2) := by ring
      simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, mcDistribution hp, y, ih.1, ih.2]
      ring
    have hz (b : Fin d) : p b * (z b)^2 =
        (if b=a then p a * (1-2*p a) else 0) + p b * (p a)^2 := by
      unfold z
      by_cases e : b = a <;> simp [e]
      ring
    constructor
    · rw [mcSplit]
      simp only [mcWord_head, Fin.cons_zero, mcTail_cons, step, h1]
      simp [z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp]
    · rw [mcSplit]
      simp only [mcWord_head, Fin.cons_zero, mcTail_cons, step, h2, hz, Finset.sum_add_distrib,
        ← Finset.sum_mul, hp]
      simp
      ring

lemma mcNonneg {p : Fin d → ℝ} (hp : ∀ a, 0 ≤ p a) (w : MCWord d k) :
    0 ≤ mcWord p w := Finset.prod_nonneg fun _ _ => hp _

noncomputable def mcEmp (w : MCWord d k) (a : Fin d) :=
  Real.sqrt (mcCount a w / k)

lemma mcCount_pos (a : Fin d) (w : MCWord d k) : 0 ≤ mcCount a w := by
  unfold mcCount
  apply Finset.sum_nonneg
  intro t _
  split <;> norm_num

lemma mcEmp_sq (w : MCWord d k) (a : Fin d) :
    mcEmp w a ^ 2 = mcCount a w / k :=
  Real.sq_sqrt (div_nonneg (mcCount_pos _ _) (Nat.cast_nonneg _))

lemma mcEmp_unit (hk : 0 < k) (w : MCWord d k) :
    ∑ a, mcEmp w a ^ 2 = 1 := by
  simp only [mcEmp_sq, ← Finset.sum_div, mcCount]
  rw [Finset.sum_comm]
  simp [hk.ne']

lemma mcError {p : Fin d → ℝ} (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (a : Fin d) (hk : 0 < k) :
    ∑ w : MCWord d k, mcWord p w * ((k:ℝ) * (Real.sqrt (p a) - mcEmp w a)^2) ≤ 1 := by
  have h := mcMoments hs a k
  have hk' : 0 < (k:ℝ) := by positivity
  rcases (hp a).eq_or_lt with hz | hz
  · simp only [← hz, Real.sqrt_zero, zero_sub, neg_sq, mcEmp_sq, mul_div_cancel₀ _ hk'.ne']
    simpa [← hz] using h.1.le.trans (by norm_num : (0:ℝ) ≤ 1)
  · apply le_of_mul_le_mul_right _ (mul_pos hk' hz)
    rw [Finset.sum_mul]
    refine le_trans (b := ∑ w : MCWord d k, mcWord p w * (mcCount a w - k*p a)^2) ?_ ?_
    · apply Finset.sum_le_sum
      intro w _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (mcNonneg hp w)
      have he : mcCount a w - (k:ℝ)*p a =
          (k:ℝ) * (mcEmp w a - Real.sqrt (p a)) * (mcEmp w a + Real.sqrt (p a)) := by
        rw [mul_assoc, mul_comm (mcEmp w a - Real.sqrt (p a)), ← sq_sub_sq, mcEmp_sq,
          Real.sq_sqrt hz.le, mul_sub, mul_div_cancel₀ _ hk'.ne']
      rw [he, mul_pow, mul_pow, sub_sq_comm (Real.sqrt _)]
      have hle : p a ≤ (mcEmp w a + Real.sqrt (p a))^2 := by
        have hnn : 0 ≤ mcEmp w a := Real.sqrt_nonneg _
        nlinarith [Real.sq_sqrt hz.le, Real.sqrt_nonneg (p a)]
      convert mul_le_mul_of_nonneg_left hle
        (show 0 ≤ (k:ℝ)^2 * (mcEmp w a - Real.sqrt (p a))^2 by positivity) using 1
      ring
    · rw [h.2]
      nlinarith [mul_nonneg hk'.le (sq_nonneg (p a))]

noncomputable def mcErr (x : Fin d → ℝ) (w : MCWord d k) :=
  (k:ℝ) * ∑ a, (|x a| - mcEmp w a)^2

noncomputable def mcProb (x : Fin d → ℝ) (a : Fin d) := (x a)^2

lemma mcHalf (hd : 0 < d) (hk : 0 < k) {x : Fin d → ℝ} (hx : ∑ a, x a^2 = 1) :
    1/2 ≤ ∑ w : MCWord d k, if mcErr x w ≤ 2*d then mcWord (mcProb x) w else 0 := by
  let p := mcProb x
  have hp : ∀ a, 0 ≤ p a := fun _ => sq_nonneg _
  have hs : ∑ a, p a = 1 := hx
  have he : ∑ w : MCWord d k, mcWord p w * mcErr x w ≤ (d:ℝ) := by
    simp only [mcErr, Finset.mul_sum]
    rw [Finset.sum_comm]
    convert Finset.sum_le_sum (s := Finset.univ) (fun a _ => mcError hp hs a hk) using 1
    · simp [p, mcProb, Real.sqrt_sq_eq_abs]
    · simp
  have hl : ∀ w : MCWord d k, 2*(d:ℝ) * mcWord p w ≤
      2*d * (if mcErr x w ≤ 2*d then mcWord p w else 0) + mcWord p w * mcErr x w := by
    intro w
    have hn := mcNonneg hp w
    have hv : 0 ≤ mcErr x w := by unfold mcErr; positivity
    split <;> nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hl w)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mcDistribution hs] at hsum
  change 1/2 ≤ ∑ w : MCWord d k, if mcErr x w ≤ 2*d then mcWord p w else 0
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by positivity)
  linarith

-- Reconstruct the signs lost by the classical code by allowing all 2^d centers.
noncomputable def mcCenter (s : Fin d → Bool) (w : MCWord d k) (a : Fin d) :=
  if s a then mcEmp w a else -mcEmp w a

lemma mcCenter_unit (hk : 0 < k) (s : Fin d → Bool) (w : MCWord d k) :
    ∑ a, mcCenter s w a ^ 2 = 1 := by
  rw [← mcEmp_unit hk w]
  apply Finset.sum_congr rfl
  intro a _
  unfold mcCenter
  split <;> simp

lemma mcCap (x : Fin d → ℝ) (w : MCWord d k) :
    ∃ s : Fin d → Bool, k * ∑ a, (x a - mcCenter s w a)^2 = mcErr x w := by
  refine ⟨fun a => decide (0 ≤ x a), ?_⟩
  unfold mcErr
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : 0 ≤ x a
  · simp [mcCenter, ha, abs_of_nonneg ha]
  · simp [mcCenter, ha, abs_of_neg (lt_of_not_ge ha)]
    ring

noncomputable def mcGood (x : Fin d → ℝ) (w : MCWord d k) :=
  if mcErr x w ≤ 2*d then mcWord (mcProb x) w else 0

lemma mcOneWord (hd : 0 < d) (hk : 0 < k) (x : Fin N → Fin d → ℝ)
    (hx : ∀ i, ∑ a, x i a ^ 2 = 1) (M : Fin N → MCEffect d k)
    (hM : ∀ i, (M i).PosSemidef) (hm : ∑ i, M i = 1) (w : MCWord d k)
    {L : ℝ} (hL : 0 ≤ L) (hmax : ∀ i, mcWord (mcProb (x i)) w ≤ L) :
    ∑ i, mcGood (x i) w * mcScore (M i) (mcWord (x i)) ≤
      L * Real.exp (4*(d:ℝ)^2) * (2^d * 2) := by
  have hb (i : Fin N) (s : Fin d → Bool) := mcBudget_pos hd (mcCenter s w) (hM i)
  calc
    _ ≤ ∑ i, L * Real.exp (4*(d:ℝ)^2) * ∑ s, mcBudget (mcCenter s w) (M i) := by
      apply Finset.sum_le_sum
      intro i _
      have hn := Finset.sum_nonneg (s := Finset.univ) (fun s _ => hb i s)
      unfold mcGood
      split
      next h =>
        obtain ⟨s,hs⟩ := mcCap (x i) w
        have hl := mcLocal hd (mcCenter_unit hk s w) (hx i) (hs.le.trans h) (hM i)
        rw [mul_assoc]
        exact mul_le_mul (hmax i) (hl.trans (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun t _ => hb i t) (mem_univ s)) (Real.exp_pos _).le))
          (mcScore_pos (hM i) _) hL
      next => rw [zero_mul]; positivity
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [Fintype.card_fun] using Finset.sum_le_sum (s := Finset.univ)
        (fun s _ => mcTotal hd (mcCenter_unit hk s w) M hm)

noncomputable def mcFactor (d : ℕ) : ℝ := 4 * 2^d * Real.exp (4*(d:ℝ)^2)

lemma mcCompare (hd : 0 < d) (hk : 0 < k) (x : Fin N → Fin d → ℝ)
    (hx : ∀ i, ∑ a, x i a ^ 2 = 1) (M : Fin N → MCEffect d k)
    (hM : ∀ i, (M i).PosSemidef) (hm : ∑ i, M i = 1) (best : MCWord d k → Fin N)
    (hbest : ∀ w i, mcWord (mcProb (x i)) w ≤ mcWord (mcProb (x (best w))) w) :
    (∑ i, mcScore (M i) (mcWord (x i))) ≤
      mcFactor d * ∑ w, mcWord (mcProb (x (best w))) w := by
  have hl (i : Fin N) : (1/2) * mcScore (M i) (mcWord (x i)) ≤
      ∑ w : MCWord d k, mcGood (x i) w * mcScore (M i) (mcWord (x i)) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (mcHalf hd hk (hx i)) (mcScore_pos (hM i) _)
  have hu (w : MCWord d k) := mcOneWord hd hk x hx M hM hm w
    (mcNonneg (p := mcProb (x (best w))) (fun _ => sq_nonneg _) w) (hbest w)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  rw [← Finset.mul_sum, Finset.sum_comm] at h
  have g := h.trans (Finset.sum_le_sum (fun w _ => hu w))
  rw [← Finset.sum_mul, ← Finset.sum_mul] at g
  unfold mcFactor
  linarith only [g]

def mcClassSet (d N k : ℕ) : Set ℝ :=
  {s | ∃ p : Fin N → Fin d → ℝ, ∃ q : MCWord d k → Fin N → ℝ,
    (∀ i a, 0 ≤ p i a) ∧ (∀ i, ∑ a, p i a = 1) ∧
    (∀ w i, 0 ≤ q w i) ∧ (∀ w, ∑ i, q w i = 1) ∧
    s = (∑ i, ∑ w, mcWord (p i) w * q w i) / N}

def mcRealSet (d N k : ℕ) : Set ℝ :=
  {s | ∃ x : Fin N → Fin d → ℝ, ∃ M : Fin N → MCEffect d k,
    (∀ i, ∑ a, x i a ^ 2 = 1) ∧ (∀ i, (M i).PosSemidef) ∧
    ∑ i, M i = 1 ∧ s = (∑ i, mcScore (M i) (mcWord (x i))) / N}

lemma mcBdd (d k : ℕ) (hN : 0 < N) : BddAbove (mcClassSet d N k) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨p,q,hp,hs,hq,ht,rfl⟩
  apply (div_le_iff₀ (show (0:ℝ) < N by positivity)).mpr
  have hb (i : Fin N) : ∑ w, mcWord (p i) w * q w i ≤ 1 := by
    rw [← mcDistribution (hs i) k]
    apply Finset.sum_le_sum
    intro w _
    apply mul_le_of_le_one_right (mcNonneg (hp i) _)
    exact (Finset.single_le_sum (fun j _ => hq w j) (mem_univ i)).trans (ht w).le
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)

lemma mcAttain (x : Fin N → Fin d → ℝ) (hx : ∀ i, ∑ a, x i a ^ 2 = 1)
    (best : MCWord d k → Fin N) :
    (∑ w, mcWord (mcProb (x (best w))) w) / N ∈ mcClassSet d N k := by
  refine ⟨fun i => mcProb (x i), fun w i => if best w = i then 1 else 0,
    fun _ _ => sq_nonneg _, hx, ?_, ?_, ?_⟩
  · intro w i
    dsimp only
    split <;> norm_num
  · intro w
    simp
  · rw [Finset.sum_comm (s := Finset.univ (α := Fin N))]
    simp

lemma mcNonempty (d N k : ℕ) [NeZero d] [NeZero N] : (mcRealSet d N k).Nonempty := by
  refine ⟨_, fun _ a => if a = 0 then 1 else 0,
    fun i => if i = 0 then 1 else 0, ?_, ?_, ?_, rfl⟩
  · intro i
    simp
  · intro i
    dsimp only
    split
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  · simp

lemma mcSup (hd : 0 < d) (hk : 0 < k) (hN : 0 < N) :
    sSup (mcRealSet d N k) ≤ mcFactor d * sSup (mcClassSet d N k) := by
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero N := ⟨hN.ne'⟩
  apply csSup_le (mcNonempty d N k)
  rintro _ ⟨x,M,hx,hM,hm,rfl⟩
  have he (w : MCWord d k) : ∃ j, ∀ i, mcWord (mcProb (x i)) w ≤ mcWord (mcProb (x j)) w := by
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image univ (fun i => mcWord (mcProb (x i)) w)
      Finset.univ_nonempty
    exact ⟨j, fun i => hj i (mem_univ i)⟩
  choose best hbest using he
  have hl := le_csSup (mcBdd d k hN) (mcAttain x hx best)
  refine (div_le_div_of_nonneg_right (mcCompare hd hk x hx M hM hm best hbest)
    (Nat.cast_nonneg N)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hl (by unfold mcFactor; positivity)

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  dsimp only
  intro d hd
  refine ⟨mcFactor d, by unfold mcFactor; positivity, 1, by decide, ?_⟩
  intro k hk N hN
  exact mcSup (by omega : 0 < d) hk
    ((Nat.choose_pos (by omega : k ≤ d+k-1)).trans_le hN)
