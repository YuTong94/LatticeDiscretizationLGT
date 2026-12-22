import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Summability on a periodic three-dimensional grid

The distance is the maximum of the three cyclic coordinate distances in
cell units. Internal labels lie at the same location. For each positive rate
the bound is uniform over *all* positive side counts, including the torus
obtained by any number of refinements. The last result covers an arbitrary
subset of the coordinates, for example after fixing a gauge.
-/

noncomputable section
namespace KS.Decay
open Finset Real

/-- One bounded list of labels per cell. -/
structure TorusIndex (n m k : ℕ) (L : Type) where
  first : ZMod n
  second : ZMod m
  third : ZMod k
  label : L
  deriving DecidableEq

variable {n m k : ℕ} {L : Type}

def TorusIndex.equiv : TorusIndex n m k L ≃ ZMod n × ZMod m × ZMod k × L where
  toFun x := (x.first, x.second, x.third, x.label)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [NeZero n] [NeZero m] [NeZero k] [Fintype L] : Fintype (TorusIndex n m k L) :=
  Fintype.ofEquiv _ TorusIndex.equiv.symm

/-- Shortest number of steps on a cycle. -/
def cyclic (x y : ZMod n) : ℝ := (x-y).valMinAbs.natAbs

theorem cyclic_self (x : ZMod n) : cyclic x x = 0 := by
  simp [cyclic, ZMod.valMinAbs_zero]

theorem cyclic_comm (x y : ZMod n) : cyclic x y = cyclic y x := by
  unfold cyclic
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]

theorem cyclic_triangle (x y z : ZMod n) :
    cyclic x z ≤ cyclic x y + cyclic y z := by
  have h := (ZMod.natAbs_valMinAbs_add_le (x-y) (y-z)).trans (Int.natAbs_add_le _ _)
  rw [sub_add_sub_cancel] at h
  unfold cyclic
  exact_mod_cast h

instance : PseudoMetricSpace (TorusIndex n m k L) where
  dist x y := max (cyclic x.first y.first)
    (max (cyclic x.second y.second) (cyclic x.third y.third))
  dist_self x := by simp only [cyclic_self, max_self]
  dist_comm x y := by simp only [cyclic_comm]
  dist_triangle x y z := by
    apply max_le
    · exact (cyclic_triangle ..).trans
        (add_le_add (le_max_left ..) (le_max_left ..))
    apply max_le
    · exact (cyclic_triangle ..).trans
        (add_le_add ((le_max_left ..).trans (le_max_right ..))
          ((le_max_left ..).trans (le_max_right ..)))
    · exact (cyclic_triangle ..).trans
        (add_le_add ((le_max_right ..).trans (le_max_right ..))
          ((le_max_right ..).trans (le_max_right ..)))

theorem sum_injection_le {I J : Type} [Fintype I] [Fintype J]
    (e : I → J) (he : Function.Injective e) (g : J → ℝ)
    (hg : ∀ j, 0 ≤ g j) :
    ∑ i, g (e i) ≤ ∑ j, g j := by
  classical
  rw [← Finset.sum_image (f := g) (s := univ) (g := e) (fun _ _ _ _ h => he h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hg j)

private def signedOffset [NeZero n] (x y : ZMod n) : Fin n × Bool :=
  ⟨⟨(x-y).valMinAbs.natAbs, (ZMod.natAbs_valMinAbs_le _).trans_lt
    (Nat.div_lt_self (NeZero.pos n) (by decide))⟩, decide (0 ≤ (x-y).valMinAbs)⟩

private theorem signedOffset_inj [NeZero n] (x : ZMod n) :
    Function.Injective (signedOffset x) := by
  intro i j h
  have he : (x-i).valMinAbs.natAbs = (x-j).valMinAbs.natAbs :=
    congrArg (fun p => p.1.val) h
  have hs : decide (0 ≤ (x-i).valMinAbs) = decide (0 ≤ (x-j).valMinAbs) :=
    congrArg Prod.snd h
  have hh : (x-i).valMinAbs = (x-j).valMinAbs := by
    simp only [decide_eq_decide] at hs
    omega
  exact sub_right_injective (ZMod.injective_valMinAbs hh)

/-- Two signed offsets per distance suffice, including at even half periods. -/
theorem cyclic_sum [NeZero n] {t : ℝ} (ht : 0 < t) (x : ZMod n) :
    ∑ y, exp (-t * cyclic x y) ≤ 2 / (1 - exp (-t)) := by
  have hq := exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  let g : Fin n × Bool → ℝ := fun p => exp (-t) ^ p.1.val
  calc
    _ = ∑ y, g (signedOffset x y) := by
      refine sum_congr rfl (fun y _ => ?_)
      simp only [g, signedOffset, cyclic, ← exp_natCast_mul, mul_comm]
    _ ≤ ∑ j, g j := sum_injection_le _ (signedOffset_inj x) g (fun j => pow_nonneg (exp_pos _).le _)
    _ = 2 * ∑ i ∈ range n, exp (-t) ^ i := by
      rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun i => exp (-t) ^ i)]
      simp only [Fintype.sum_bool, g, two_mul, Finset.sum_add_distrib]
    _ ≤ _ := by
      apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
      rw [mul_assoc, ← neg_sub, mul_neg, geom_sum_mul]
      linarith [pow_nonneg (exp_pos (-t)).le n]

private theorem sum_product [NeZero n] [NeZero m] [NeZero k] [Fintype L]
    (a : ZMod n → ℝ) (b : ZMod m → ℝ) (c : ZMod k → ℝ) :
    (∑ x : TorusIndex n m k L, a x.first * (b x.second * c x.third)) =
    ((∑ i, a i) * ((∑ j, b j) * (∑ l, c l))) * (Fintype.card L : ℝ) := by
  rw [← TorusIndex.equiv.symm.sum_comp]
  simp only [Fintype.sum_prod_type, TorusIndex.equiv, Equiv.coe_fn_symm_mk]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  ring

private theorem torus_exp_le {η : ℝ} (hη : 0 < η) (x y : TorusIndex n m k L) :
    exp (-η * dist x y) ≤
      exp (-(η/3) * cyclic x.first y.first) *
      (exp (-(η/3) * cyclic x.second y.second) *
      exp (-(η/3) * cyclic x.third y.third)) := by
  rw [← exp_add, ← exp_add]
  apply exp_le_exp.mpr
  have h₁ : cyclic x.first y.first ≤ dist x y := le_max_left ..
  have h₂ : cyclic x.second y.second ≤ dist x y := (le_max_left ..).trans (le_max_right ..)
  have h₃ : cyclic x.third y.third ≤ dist x y := (le_max_right ..).trans (le_max_right ..)
  linarith [mul_le_mul_of_nonneg_left h₁ hη.le, mul_le_mul_of_nonneg_left h₂ hη.le,
    mul_le_mul_of_nonneg_left h₃ hη.le]

/-- A uniform sum for the maximum distance on periodic rectangular grids. -/
theorem torus_sum [NeZero n] [NeZero m] [NeZero k] [Fintype L] {η : ℝ} (hη : 0 < η)
    (x : TorusIndex n m k L) :
    ∑ y, exp (-η * dist x y) ≤ (2 / (1 - exp (-(η / 3))))^3 * (Fintype.card L : ℝ) := by
  have ht : 0 < η/3 := by linarith
  have hc : 0 ≤ 2 / (1 - exp (-(η/3))) :=
    div_nonneg zero_le_two (sub_nonneg.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)).le)
  refine (Finset.sum_le_sum (fun y _ => torus_exp_le hη x y)).trans ?_
  rw [sum_product (L := L)
      (fun i => exp (-(η/3)*cyclic x.first i))
      (fun j => exp (-(η/3)*cyclic x.second j))
      (fun l => exp (-(η/3)*cyclic x.third l)),
      pow_succ, sq, mul_assoc (2 / (1 - exp (-(η / 3))))]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul (cyclic_sum ht x.first) _ _ hc
  · exact mul_le_mul (cyclic_sum ht x.second) (cyclic_sum ht x.third)
      (sum_nonneg fun _ _ => (exp_pos _).le) hc
  · exact mul_nonneg (sum_nonneg fun _ _ => (exp_pos _).le)
      (sum_nonneg fun _ _ => (exp_pos _).le)

theorem torus_growth (L : Type) [Fintype L] {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m k : ℕ) [NeZero n] [NeZero m] [NeZero k] (x : TorusIndex n m k L),
      ∑ y, exp (-η * dist x y) ≤ C := by
  refine ⟨max 1 ((2 / (1 - exp (-(η/3))))^3 * (Fintype.card L : ℝ)),
    zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro n m k _ _ _ x
  exact (torus_sum hη x).trans (le_max_right ..)

/-- Removing indices or increasing distances preserves the bound. -/
theorem torus_subset_sum {X : Type} [Fintype X] [PseudoMetricSpace X]
    [NeZero n] [NeZero m] [NeZero k] [Fintype L] {η : ℝ} (hη : 0 < η)
    (e : X → TorusIndex n m k L) (he : Function.Injective e)
    (hd : ∀ x y, dist (e x) (e y) ≤ dist x y) (x : X) :
    ∑ y, exp (-η * dist x y) ≤ (2 / (1 - exp (-(η / 3))))^3 * (Fintype.card L : ℝ) := by
  refine le_trans ?_ (le_trans
    (sum_injection_le e he (fun z => exp (-η * dist (e x) z)) (fun _ => (exp_pos _).le))
    (torus_sum hη (e x)))
  exact sum_le_sum fun y _ => exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (hd x y) (neg_nonpos.mpr hη.le))

/-! ## Uniform doubling of balls for the localization windows -/

/-- A signed displacement is recovered from half its absolute value
rounded down and a tag recording its sign and parity. -/
private def tag (x : ZMod n) : Fin 4 :=
  ⟨x.valMinAbs.natAbs % 2 + if x.valMinAbs < 0 then 2 else 0, by split <;> omega⟩

private def shrink (x : ZMod n) : ZMod n := ↑(x.valMinAbs.natAbs / 2)

private theorem shrink_eq [NeZero n] (x : ZMod n) :
    (shrink x).valMinAbs.natAbs = x.valMinAbs.natAbs / 2 := by
  have h := (Nat.div_le_self x.valMinAbs.natAbs 2).trans (ZMod.natAbs_valMinAbs_le x)
  rw [shrink, ZMod.valMinAbs_natCast_of_le_half h, Int.natAbs_natCast]

private theorem shrink_inj [NeZero n] {x y : ZMod n} (h : shrink x = shrink y)
    (ht : tag x = tag y) : x = y := by
  have h₁ := congrArg (fun a => a.valMinAbs.natAbs) h
  simp only [shrink_eq] at h₁
  have h₂ := congrArg Fin.val ht
  simp only [tag] at h₂
  apply ZMod.injective_valMinAbs
  split_ifs at h₂ <;> omega

private theorem shrink_lt [NeZero n] {M : ℝ} {x y : ZMod n}
    (h : cyclic x y < M) (j : ZMod n) :
    cyclic j (j - shrink (x-y)) < M/2 := by
  unfold cyclic at *
  rw [sub_sub_cancel, shrink_eq]
  apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  refine lt_of_le_of_lt ?_ h
  exact_mod_cast Nat.div_mul_le_self (x-y).valMinAbs.natAbs 2

private def halveAt (i j a : TorusIndex n m k L) :
    TorusIndex n m k L × (Fin 4 × Fin 4 × Fin 4) :=
  (⟨j.first - shrink (i.first - a.first),
    j.second - shrink (i.second - a.second),
    j.third - shrink (i.third - a.third), a.label⟩,
    tag (i.first - a.first), tag (i.second - a.second), tag (i.third - a.third))

private theorem halveAt_inj [NeZero n] [NeZero m] [NeZero k] (i j : TorusIndex n m k L) :
    Function.Injective (halveAt i j) := by
  intro a b h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := TorusIndex.mk.inj (congrArg Prod.fst h)
  have tt := congrArg Prod.snd h
  simp only [halveAt, Prod.mk.injEq] at tt
  obtain ⟨t₁,t₂,t₃⟩ := tt
  apply TorusIndex.equiv.injective
  exact Prod.ext (sub_right_injective (shrink_inj (sub_right_injective h₁) t₁))
    (Prod.ext (sub_right_injective (shrink_inj (sub_right_injective h₂) t₂))
      (Prod.ext (sub_right_injective (shrink_inj (sub_right_injective h₃) t₃)) h₄))

/-- A ball of radius M injects into a ball of radius M/2 times 64 tags.
The two centers need not agree. -/
theorem torus_doubling [NeZero n] [NeZero m] [NeZero k] [Fintype L]
    (M : ℝ) (i j : TorusIndex n m k L) :
    ((univ.filter fun a => dist i a < M).card : ℝ) ≤
      64 * ((univ.filter fun a => dist j a < M/2).card : ℝ) := by
  let s := univ.filter fun a => dist i a < M
  let t := univ.filter fun a => dist j a < M/2
  have he : ∀ a ∈ s, halveAt i j a ∈ t ×ˢ (univ : Finset (Fin 4 × Fin 4 × Fin 4)) := by
    intro a ha
    have h := (mem_filter.mp ha).2
    change max (cyclic i.first a.first)
      (max (cyclic i.second a.second) (cyclic i.third a.third)) < M at h
    obtain ⟨h₁,h₂,h₃⟩ : cyclic i.first a.first < M ∧ cyclic i.second a.second < M ∧
        cyclic i.third a.third < M := by simpa only [max_lt_iff] using h
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
    exact max_lt_iff.mpr ⟨shrink_lt h₁ j.first,
      max_lt_iff.mpr ⟨shrink_lt h₂ j.second, shrink_lt h₃ j.third⟩⟩
  have hc := Finset.card_le_card_of_injOn _ he (halveAt_inj i j).injOn
  rw [Finset.card_product, Finset.card_univ, mul_comm] at hc
  have h64 : Fintype.card (Fin 4 × Fin 4 × Fin 4) = 64 := by simp
  rw [h64] at hc
  exact_mod_cast hc

end KS.Decay
