import KSRefinement.BlockLocalization
import KSRefinement.GaussianLifts

/-!
# The actual slab as a Gaussian hierarchy

A parameter chooses an arbitrary positive preliminary refinement d.
At depth m there are d sᵐ microscopic spacings per current spacing.
All angular products have one constant for the whole depth, even as
d varies.
-/

noncomputable section
namespace KS.Block
open Fiber Rooted Iteration Real
open Cover (Site Edge Field Face)
open Slab (decayRate decayRate_pos)

variable {M N s : ℕ} {c μ K : ℝ} {ι : Type}

def transport (M N : ℕ) (c : ℝ) (A : Field) : Field :=
  fun a => ∑' b, angles M N c a b * A b

theorem transport_sum (hc : 0 < c) (hM : 0 < M) (hN : 0 < N)
    {A : Field} (ha : Slab.boundedField A) (a : Edge) :
    HasSum (fun b => angles M N c a b * A b) (transport M N c A a) := by
  obtain ⟨C,_,h⟩ := ha
  have hs : Summable (angles M N c a) := (induced_row hc hM hN a).div_const _
  apply Summable.hasSum
  refine Summable.of_norm_bounded _ (hs.norm.mul_right C) ?_
  intro b
  rw [norm_mul,Real.norm_eq_abs (A b)]
  exact mul_le_mul_of_nonneg_left (h b) (norm_nonneg _)

theorem curvature (hc : 0 < c) (hM : 0 < M) (hN : 0 < N) (hm : 0 < μ)
    (hg : μ < decayRate c) {A : Field} (ha : Slab.boundedField A)
    (hk : 0 ≤ K) (hcurl : ∀ f, |Cover.curl A f| ≤ K) (f : Face) :
    |Cover.curl (transport M N c A) f| ≤
      (4 * μ⁻¹ * gradientCost c * Cover.volume (decayRate c - μ)) * (N:ℝ)^(-2:ℝ) * K := by
  obtain ⟨L,hl,hb⟩ := ha
  have hd := (differences hc hM hN).move (Tent.origin hN)
  have he : Cover.move (Tent.origin hN) (angles M N c) = angles M N c := by
    funext a
    rcases a with ⟨x,i⟩
    have hh : Cover.anchor (Tent.origin hN) = 0 := by funext j; rfl
    rw [Cover.move,Cover.shift_apply,hh,zero_add]
  rw [he] at hd
  exact Cover.curvature hd (gradientCost_pos hc).le hm hg (gauge hc hM hN)
    (transport_sum hc hM hN ⟨L,hl,hb⟩) hl hb hk hcurl f

def lifts (hc : 0 < c) (hs : 2 ≤ s) (d : ι → ℕ) (hd : ∀ a, 0 < d a) :
    Cover.GaussianLifts ι s (decayRate c) (gradientCost c) := by
  have hp : 0 < s := by omega
  refine {
    grouping := hs
    constant := (gradientCost_pos hc).le
    P := fun a m l => angles (d a * s^m) (s^(l+1)) c
    gauge := fun a m l => gauge hc (mul_pos (hd a) (pow_pos hp m)) (pow_pos hp (l+1))
    translate := fun a m l => covariant (mul_pos (hd a) (pow_pos hp m)) (pow_pos hp (l+1)) _
    bounded := fun a m => bounded hc (mul_pos (hd a) (pow_pos hp m)) (pow_pos hp (0+1))
    gradients := fun a m l => differences hc (mul_pos (hd a) (pow_pos hp m)) (pow_pos hp (l+1))
    compose := ?_ }
  intro a m l i j
  simpa only [pow_add,← mul_assoc,pow_one,Nat.zero_add] using
    G4 hc (mul_pos (hd a) (pow_pos hp m)) (pow_pos hp (l+1)) hp i j

theorem products (hc : 0 < c) (hs : 2 ≤ s) (d : ι → ℕ) (hd : ∀ a, 0 < d a)
    (hm : 0 < μ) (hg : μ < decayRate c) {J : ℕ} (D : Degree J) :
    ProductEstimate (s:ℝ) D (((lifts hc hs d hd).hierarchy hm hg).D D) :=
  ((lifts hc hs d hd).hierarchy hm hg).products D

end KS.Block
