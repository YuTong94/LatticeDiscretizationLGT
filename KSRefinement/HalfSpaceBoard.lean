import KSRefinement.HalfSpaceSchwarz
import KSRefinement.BoardLabels

/-!
# Bounded labels on even periodic chessboards

Each label is given in its actual orientation at each tile. The
reflection condition identifies the copy across each possible cut.
No bound on how many times an even side is divisible by two is used.
-/

noncomputable section
namespace KS
open MeasureTheory Finset

variable {N T : ℕ} {P : Plane}

namespace Plane.Half

theorem one : P.Half (1 : SpaceTime N T → ℝ) :=
  ⟨measurable_const,⟨1,fun U => by simp⟩,fun _ _ _ => rfl⟩

theorem mul {f g : SpaceTime N T → ℝ} (hf : P.Half f) (hg : P.Half g) :
    P.Half (f * g) := by
  obtain ⟨a,ha⟩ := hf.bound
  obtain ⟨b,hb⟩ := hg.bound
  refine ⟨hf.meas.mul hg.meas,⟨a*b,fun U => ?_⟩,fun U V huv => ?_⟩
  · rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (ha _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (ha U))
  simp only [Pi.mul_apply,hf.local_eq U V huv,hg.local_eq U V huv]

end Plane.Half

namespace Reflection
variable {I A : Type} [Fintype I] {G : Faces I} {μ : Measure (SpaceTime N T)}
  (f : I → A → SpaceTime N T → ℝ)

def expectation (μ : Measure (SpaceTime N T)) (v : I → A) :=
  ∫ U, ∏ i, f i (v i) U ∂μ

namespace Faces.Cut
variable (C : G.Cut)

def piece (v : I → A) : SpaceTime N T → ℝ :=
  ∏ i, if C.side i then f i (v i) else 1

theorem half (hs : ∀ i, C.side i = true → ∀ a, P.Half (f i a)) (v : I → A) :
    P.Half (C.piece f v) := by
  apply prod_induction _ _ (fun _ _ h₁ h₂ => h₁.mul h₂) Plane.Half.one
  intro i _
  split
  · exact hs _ ‹_› _
  exact Plane.Half.one

theorem assemble (he : ∀ i, C.side i = true → ∀ a U, f i a (P.onGrid U) = f (C.mirror i) a U)
    (v w : I → A) :
    P.pair μ (C.piece f v) (C.piece f w) =
      expectation f μ (fun i => if C.side i then v i else w (C.mirror i)) := by
  unfold Plane.pair expectation
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun U => ?_
  simp only [piece,Finset.prod_apply]
  rw [← Equiv.prod_comp C.mirror
    (fun i => (if C.side i then f i (w i) else 1) (P.onGrid U)),← prod_mul_distrib]
  refine Fintype.prod_congr _ _ fun i => ?_
  cases hi : C.side i with
  | false =>
    have hp : C.side (C.mirror i) = true := by rw [C.flip,hi]; rfl
    simp only [hi,hp,if_true,if_false,Bool.false_eq_true,Pi.one_apply,one_mul]
    rw [he _ hp,C.invol]
  | true => simp [hi,C.flip]

variable [NeZero N] [NeZero T]

theorem square [IsFiniteMeasure μ] (h : Plane.Positive μ)
    (hs : ∀ i, C.side i = true → ∀ a, P.Half (f i a))
    (he : ∀ i, C.side i = true → ∀ a U, f i a (P.onGrid U) = f (C.mirror i) a U) (v : I → A) :
    expectation f μ v ^ 2 ≤ expectation f μ (C.front v) * expectation f μ (C.back v) := by
  have heq := h.schwarz (C.half f hs v) (C.half f hs (v ∘ C.mirror))
  simpa only [C.assemble f he,Function.comp_apply,C.invol,ite_self,front,back] using heq

end Faces.Cut

variable [NeZero N] [NeZero T]

/-- Apply the finite-label estimate when the adjacency graph admits a
compatible reflecting cut across every face. -/
theorem chessboard_of_cuts [Nonempty I] [Fintype A] [IsFiniteMeasure μ]
    (hm : Plane.Positive μ) (G : Faces I) (hn : ∀ i a U, 0 ≤ f i a U)
    (hc : ∀ e : G.E, ∃ (C : G.Cut) (P : Plane), C.side (G.s e) ≠ C.side (G.t e) ∧
      ∀ i, C.side i = true → ∀ a, P.Half (f i a) ∧
        ∀ U, f i a (P.onGrid U) = f (C.mirror i) a U)
    (v : I → A) : expectation f μ v ≤
      ∏ i, expectation f μ (fun _ => v i) ^ ((Fintype.card I : ℝ)⁻¹) := by
  classical
  have hp' (w : I → A) : 0 ≤ expectation f μ w :=
    integral_nonneg fun U => prod_nonneg fun i _ => hn i (w i) U
  refine chessboard (expectation f μ) _ hp' (Faces.label_step (G := G) _ ?_) v
  intro e
  obtain ⟨C,P,hd,hp⟩ := hc e
  exact ⟨C,hd,C.square f hm (P := P) (fun i hi a => (hp i hi a).1)
    (fun i hi a => (hp i hi a).2)⟩

/-- Full root inequality for a finite family of bounded nonnegative
functions on a periodic board with even side counts. For each coordinate
cut of the tile grid, the corresponding plane of the fine grid may be
translated and rescaled. Its action on the copies is specified by
the last equality. -/
theorem even_chessboard [Nonempty I] [Fintype A] [IsFiniteMeasure μ]
    (hm : Plane.Positive μ) {M L : ℕ} [NeZero M] [NeZero L] (e : I ≃ Grid.Point M L)
    (he : Torus.EvenSizes M L) (hn : ∀ i a U, 0 ≤ f i a U)
    (hc : ∀ Q : Plane, ∃ P : Plane, ∀ i, (Torus.cut e Q he).side i = true →
      ∀ a, P.Half (f i a) ∧ ∀ U, f i a (P.onGrid U) = f ((Torus.cut e Q he).mirror i) a U)
    (v : I → A) : expectation f μ v ≤
      ∏ i, expectation f μ (fun _ => v i) ^ ((Fintype.card I : ℝ)⁻¹) := by
  refine chessboard_of_cuts f hm (Torus.faces e) hn ?_ v
  rintro ⟨x,d⟩
  let Q := Torus.cutAt x d
  obtain ⟨P,hp⟩ := hc Q
  refine ⟨Torus.cut e Q he,P,?_,hp⟩
  simp only [Torus.cut,Torus.faces,Equiv.apply_symm_apply]
  exact Torus.split_at he x d

end Reflection
end KS
