import KSRefinement.CovariantEnvelope
import KSRefinement.AffineBarrier

/-!
# A finite family of forced covariant equations

The source of each differentiated equation may depend on the largest
derivative among all the sections at the same time.
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable {U : Config N} {X Y : Section N} {A B C K L J D E F Z : ℝ}
variable (i j : Fin 2) (x : Vertex N)
open Set
variable {V : ℝ → Config N} {t a b r : ℝ} {s : Set ℝ} {P : ℝ → Section N}
variable {R : Fin 2 → Section N} {S : ℝ}
variable {I : Type} [Finite I] {f : ℝ → I → Section N}

def RegularAt (V : ℝ → Config N) (f : ℝ → I → Section N) (A B S C a t : ℝ) (k : I) : Prop :=
  ∃ (Y : Section N) (R : Fin 2 → Section N),
    HeatAt V (fun u => f u k) Y (Ici a) t ∧
    (∀ i, HeatAt V (fun u => plus (V u) i (f u k)) (R i) (Ici a) t) ∧
    ‖f t k‖ ≤ A ∧ ‖Y‖ ≤ B ∧
    ∀ L : ℝ, (∀ l i, ‖plus (V t) i (f t l)‖ ≤ L) → ∀ i, ‖R i‖ ≤ S + C*L

def envelope (V : ℝ → Config N) (f : ℝ → I → Section N) (a t : ℝ)
    (k : I × Vertex N) := profile (V t) (f t k.1) (t-a) k.2

omit [Finite I] in
theorem RegularAt.continuous {k : I × Vertex N} (h : RegularAt V f A B S C a t k.1) :
    ContinuousWithinAt (fun u => envelope V f a u k) (Ici a) t := by
  obtain ⟨Y,R,h,hd,_⟩ := h
  exact (profile_deriv k.2 h hd a).continuousWithinAt

omit [Finite I] in
theorem RegularAt.peak {k : I × Vertex N} (h : RegularAt V f A B S C a t k.1)
    (ht : a < t) (h₁ : t-a ≤ 1) (he : ∀ l, envelope V f a t l ≤ envelope V f a t k) :
    ∃ v, HasDerivAt (fun u => envelope V f a u k) v t ∧
      v ≤ forcingCost A B S + forcingRate C * envelope V f a t k := by
  obtain ⟨Y,R,h,hd,ha,hb,hR⟩ := h
  refine ⟨_,(profile_deriv k.2 h hd a).hasDerivAt (Ici_mem_nhds ht),?_⟩
  refine profile_differential (U := V t) (X := f t k.1) (Y := Y) (R := R) (S := S) (C := C)
    k.2 ha hb (sub_pos.mpr ht) h₁ (fun y => he (k.1,y)) (hR _ ?_)
  intro l i
  exact profile_gradient (U := V t) (X := f t l) (W := envelope V f a t k) (fun y => he (l,y)) (sub_pos.mpr ht) i

def short (C r : ℝ) := 0 < r ∧ r ≤ 1 ∧ forcingRate C * r ≤ 1/2

theorem envelope_le (h : ∀ t ∈ Icc a b, ∀ k, RegularAt V f A B S C a t k)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hs : short C (b-a)) (k : I × Vertex N) :
    envelope V f a b k ≤ ceiling A B S := by
  have hab := (sub_pos.mp hs.1).le
  refine affine_maximum hab (fun l t ht => ((h t ht l.1).continuous (k := l)).mono
      Icc_subset_Ici_self) ?_ (sq_nonneg A) ?_ ?_ ?_ hs.2.1 hs.2.2 k
  · intro l
    obtain ⟨_,_,_,_,hx,_⟩ := h a (left_mem_Icc.mpr hab) l.1
    rw [envelope,profile,sub_self,zero_smul,add_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ l.2).trans hx) 2
  · intro t ht l hm
    exact (h t ⟨ht.1.le,ht.2⟩ l.1).peak ht.1
      ((sub_le_sub_right ht.2 a).trans hs.2.1) hm
  · unfold forcingCost
    positivity
  unfold forcingRate
  positivity

theorem smoothing (h : ∀ t ∈ Icc a b, ∀ k, RegularAt V f A B S C a t k)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hs : short C (b-a)) (k : I) (i : Fin 2) :
    ‖plus (V b) i (f b k)‖ ≤ ceiling A B S / (b-a) := by
  have h₁ : 1 ≤ ceiling A B S / (b-a) := by
    rw [one_le_div hs.1]
    exact hs.2.1.trans (ceiling_one ha hb _)
  exact (profile_gradient (U := V b) (X := f b k)
    (fun y => envelope_le h ha hb hs (k,y)) hs.1 i).trans (Real.sqrt_le_iff.mpr
      ⟨zero_le_one.trans h₁,le_self_pow₀ h₁ (by decide : 2 ≠ 0)⟩)

end KS.WilsonHeat
