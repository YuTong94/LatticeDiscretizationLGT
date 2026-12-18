import KSRefinement.ChildEvaluation

/-!
# The diagonal transport is the physical response

Take limits on the unrestricted lift one child at a time. At the
limiting independent field the deleted columns contribute zero.
The sum with the loop prefactor is exactly the prescribed diagonal
operator, for every retained degree.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology Rooted Iteration Finset
open Cover (Edge Field Component Site Child)
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {c μ : ℝ} {k m i n : ℕ} {d : Degree 5}

theorem independent_field (S : Schedule) (m : ℕ) (a : Child S.s) {x : LogField}
    (hx : Independent x) :
    ((unrestricted S).estimate (finer m) 0 0 (fun _ => a)).field (p := 2) le_rfl x =
      (S.G.H.estimate (finer m) 0 0 (fun _ => a)).field (p := 2) le_rfl x := by
  apply lp.ext
  funext e
  apply mul_left_cancel₀ (growth_pos 2 Cover.radius e).ne'
  apply (((unrestricted S).estimate (finer m) 0 0 (fun _ => a)).field_sum le_rfl x e).unique
  refine ((S.G.H.estimate (finer m) 0 0 (fun _ => a)).field_sum le_rfl x e).congr_fun ?_
  intro j
  let T := (unrestricted S).lift (finer m) 0 0 (fun _ => a)
  change T e j * x j = Cover.independent T e j * x j
  unfold Cover.independent
  split
  next hj => rw [hx _ hj,mul_zero,mul_zero]
  rfl

theorem child_limit (S : Schedule) (m : ℕ) (a : Child S.s) {x : LogField}
    (hx : Independent x) (hn : 0 < n) (v : Coeff Component n) :
    Tendsto (fun i => tangentDensity S.positive v (Cover.anchor a) (tangentMinimum S.c S.k m i x))
      atTop (𝓝 (form S.positive 0 Cover.radius n
        (S.G.H.along hn (finer m) 0 0 (fun _ => a) v) (fun _ => x))) := by
  have ht := probe_limit S.positive ((unrestricted S).along hn (finer m) 0 0 (fun _ => a) v) x
  have he : form S.positive 0 Cover.radius n
      ((unrestricted S).along hn (finer m) 0 0 (fun _ => a) v) (fun _ => x) =
      form S.positive 0 Cover.radius n
      (S.G.H.along hn (finer m) 0 0 (fun _ => a) v) (fun _ => x) := by
    unfold Hierarchy.along
    refine (((unrestricted S).estimate (finer m) 0 0 (fun _ => a)).substitute
      (p := 2) le_rfl hn v (fun _ => x)).trans ?_
    refine Eq.trans ?_ ((S.G.H.estimate (finer m) 0 0 (fun _ => a)).substitute
      (p := 2) le_rfl hn v (fun _ => x)).symm
    rw [independent_field S m a hx]
    rfl
  rw [he] at ht
  exact ht.congr' (Eventually.of_forall fun i => (child_evaluation S m i a x hn v).symm)

theorem transport_limit (S : Schedule) (m : ℕ) (d : Degree 5) (v : Space Component d)
    {x : LogField} (hx : Independent x) :
    Tendsto (fun i => tangentBlock S.c S.k m i S.positive d v x) atTop
      (𝓝 (form S.positive 0 Cover.radius d.k (S.transport d m v) (fun _ => x))) := by
  have hn : 0 < d.k := zero_lt_two.trans_le d.minDeg
  have h := (tendsto_finsetSum univ (fun a _ => child_limit S m a hx hn v)).const_mul
    (((2:ℝ)^S.k)^((1:ℝ)-d.ell))
  have hd : S.transport d m v = S.G.H.D d (finer m) 0 v := rfl
  rw [hd,Hierarchy.D_apply,map_smul,map_sum,_root_.smul_apply,
    _root_.sum_apply,smul_eq_mul]
  rw [show (S.G.s:ℝ)^((1:ℝ)-d.ell) = ((2:ℝ)^S.k)^((1:ℝ)-d.ell) by
    change ((2^S.k:ℕ):ℝ)^_ = _; push_cast; rfl]
  exact h.congr' (Eventually.of_forall fun i => (tangent_children _ _ _ _ _ _ _ _).symm)

end KS.Tile.ShellChart

noncomputable section
namespace KS.Block
open Iteration Rooted Trial Axial Tile Tile.ShellChart Filter Topology
open Cover (Component)
open scoped Classical
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {c μ : ℝ} {k r m i : ℕ} {d : Degree 5}

theorem transport_tangent (c : ℝ) (r : ℕ) : TransportTangent c r :=
  fun {_} _ _ m d _ v _ hx => transport_limit _ m d v hx.1

theorem physical_response (c : ℝ) (r : ℕ) : ResponseLaw c r := TransportTangent.law (transport_tangent c r)

theorem InitialJets.construct_of_gaussian {v : Jets} (h : InitialJets S v)
    (hg : GaussianTangent S.c S.k) :
    ∃ μ, ∃ hp : 0 < μ, ∃ hl : μ ≤ S.μ,
    ∃ F : Interaction (S.withWeight hp hl), ∃ hF : F.Regular,
      MatchedOrbit hF ∧ ∀ e, SameTensor Cover.radius S.μ μ (v e) (F.atRatio 0 e) :=
  h.construct_of_tangents hg (transport_tangent S.c S.k)

end KS.Block
