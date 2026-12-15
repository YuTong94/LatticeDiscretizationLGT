import KSRefinement.EquilibriumRepeat

/-!
# A quadratic comparison of single-bond increments on agreeing patches

The finite part cancels at every root. Beyond the patch we use the
curvature bound on the tail coefficients, preserving two powers of
the plaquette size independently of the two periods.
-/
noncomputable section
namespace KS.Flat
open Axial Cover Trial Block Grid Real Finset Cube
open scoped Classical

variable {N T k : ℕ} [NeZero N] [NeZero T] {μ R D δ t : ℝ} {v w : Jets} {B V : Links}

def MatchAt {N T : ℕ} [NeZero N] [NeZero T] (z : Center N T) (R : ℝ) (B V : Links) : Prop :=
  ∀ e : Edge, dist (position (project N T e.1)) z < R → B e = V e

theorem MatchAt.shrink {z z' : Center N T} {r : ℝ}
    (h : MatchAt z R B V) (hr : r + dist z' z ≤ R) : MatchAt z' r B V := by
  intro e he
  exact h e ((dist_triangle _ z' _).trans_lt ((add_lt_add_right he _).trans_le hr))

theorem increment_tail (x : Source N T k → ℝ) (i : Source N T k) (s : ℝ)
    (h : MatchAt (finePos N T k i) (R+R) B V)
    (hw : ∀ z U V, (∀ e : Edge, (size (e.1-z):ℝ) < R → U e = V e) →
      scaledRoot μ t v z U - scaledRoot (μ/2) t w z U =
      scaledRoot μ t v z V - scaledRoot (μ/2) t w z V) :
    let F := fun B => rootedTotal N T k μ t v ∘ background N T k B
    let G := fun B => rootedTotal N T k (μ/2) t w ∘ background N T k B
    (F B (x+s • unit i) - F B x) - (F V (x+s • unit i) - F V x) =
      (G B (x+s • unit i) - G B x) - (G V (x+s • unit i) - G V x) := by
  simp only [Function.comp_apply,rootedTotal,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rcases le_total R (dist (finePos N T k i) (rootPos N T k z)) with hz|hz
  · have hh (U : Links) := hw (site z) _ _ (fun e he => coordinate_agree U x i s z e
      (he.trans_le hz))
    linarith only [hh B,hh V]
  have hm : MatchAt (rootPos N T k z) R B V :=
    h.shrink (by rw [dist_comm]; exact add_le_add_left hz R)
  have he (y : Source N T k → ℝ) (e : Edge) (hr : (size (e.1-site z):ℝ) < R) :
      background N T k B y e = background N T k V y e := by
    have hc : dist (position (project N T (cell (2^k) e.1))) (rootPos N T k z) < R :=
      ((dist_project N T _ _).trans (Nat.cast_le.mpr (cell_dist (by positivity) _ _))).trans_lt hr
    simp only [background,realize,reference,hm (cell (2^k) e.1,e.2) hc]
  linarith only [hw _ _ _ (he x),hw _ _ _ (he (x+s • unit i))]

theorem increment_agreement (hm : 0 < μ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B V : Links,
      ∀ {D : ℝ} {v : Jets}, (∀ d, ‖v d‖ ≤ D) → ∀ {t : ℝ}, |t| ≤ 1 →
      ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 → ∀ x (i : Source N T k) (s R : ℝ),
        MatchAt (finePos N T k i) (R+R) B V →
        (∀ U ∈ ({B,V} : Set Links), Axial.Regular δ (background N T k U x)) →
        (∀ U ∈ ({B,V} : Set Links), Axial.Regular δ (background N T k U (x+s • unit i))) →
        let F := fun U => rootedTotal N T k μ t v ∘ background N T k U
        |(F B (x+s • unit i) - F B x) - (F V (x+s • unit i) - F V x)| ≤
          D*C*exp (-(μ/2)*R)*δ^2 := by
  obtain ⟨C,hc,h⟩ := coordinate_cost (half_pos hm) k
  refine ⟨2*exp (μ/2)*C,by positivity,?_⟩
  intro N T _ _ B V D v hv t ht δ hd hd' x i s R ha hx hy
  obtain ⟨w,hw,he⟩ := root_tail hm R hv
  dsimp only
  rw [increment_tail x i s ha (he t)]
  have hh (U) (hu : U ∈ ({B,V} : Set Links)) :=
    h N T U hw ht hd hd' x i s (hx U hu) (hy U hu)
  exact (abs_sub _ _).trans ((add_le_add (hh B (by simp)) (hh V (by simp))).trans_eq (by ring))

end KS.Flat
