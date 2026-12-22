import KSRefinement.TrackDirection
import KSRefinement.TrackReference

/-!
# Free endpoint momentum and its diagonal divergence

At zero duration the left angular momentum equals the normal
coordinate of the endpoint. Its differential on the diagonal is
the identity in the three directions at each link.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

open Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {x : E}
  {A B C D : ℝ} {f g : E → Motion N} {a : E → ℝ}

variable {p : Data N} {v : ℝ → Motion N} {l : ℝ}

variable {e : Link N} {j : Fin 3}
variable {H K : Data N → ℝ}
open Hamiltonian
variable {i : Link N × Fin 3}

theorem safe_diagonal (U : Config N) : Safe (inputs U U 0) :=
  safe_of_short ((base_le U).trans_lt (by norm_num)) (by simp) (by norm_num)

theorem free_run (U : Config N) {x : Angular N} (hx : ‖x‖ < 1/384) :
    run (inputs U (terminal U x) 0) = reference U x :=
  sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero] using! quadratic_velocity U hx (s := 0) (by norm_num)))

theorem free_tangent (q : SU2) (y : Color) :
    tangent q y 1 = Cube.embed y * ((rotate y * q : SU2) : Quat) := by
  rw [tangent,one_smul,Submonoid.coe_mul,rotate_val,((Commute.refl _).exp_left).eq,mul_assoc]

theorem free_component (U : Config N) {x : Angular N} (hx : ‖x‖ < 1/384)
    (i : Link N × Fin 3) : component i (inputs U (terminal U x) 0) = x i := by
  rw [component,drive,momentum,free_run U hx,at_time]
  let q := terminal U x i.1.1 i.1.2
  change Axial.tangentCoord i.2 (tangent (U i.1.1 i.1.2) (colors x i.1) 1 *
    star (q:Quat)) = x i
  rw [free_tangent]
  change Axial.tangentCoord i.2 (Cube.embed (colors x i.1) * (q:Quat) * star (q:Quat)) = x i
  rw [mul_assoc,show (q:Quat) * star (q:Quat) = 1 from q.property.2,mul_one,embed_coord]
  rfl

def singleAxis (i : Link N × Fin 3) : Angular N := fun k => if k = i then 1 else 0

omit [NeZero N] in
theorem single_embed (i : Link N × Fin 3) (l : Link N) :
    Cube.embed (colors (singleAxis i) l) = if l = i.1 then Axial.gen i.2 else 0 := by
  rcases i with ⟨e,j⟩
  by_cases hl : l = e
  · subst l
    simp [embed_apply,colors,singleAxis,ite_smul]
  simp [embed_apply,colors,singleAxis,hl]

omit [NeZero N] in
theorem single_rate (U : Config N) (i : Link N × Fin 3) :
    HasDerivAt (fun t : ℝ => base (terminal U (t • singleAxis i))) (basis (base U) i.1 i.2) 0 := by
  rw [hasDerivAt_pi]
  intro l
  have he (t : ℝ) : base (terminal U (t • singleAxis i)) l =
      geodesic (U l.1 l.2) (colors (singleAxis i) l) t := (geodesic_eq _ _ _).symm
  simp only [he]
  have hh := geodesic_d (U l.1 l.2) (colors (singleAxis i) l) 0
  rw [tangent,zero_smul,NormedSpace.exp_zero,one_mul,single_embed] at hh
  by_cases hl : l = i.1
  · subst l
    simpa only [basis,ite_true,base] using hh
  simpa only [basis,ite_eq_right hl,zero_mul] using hh

theorem diagonal_component (U : Config N) (i : Link N × Fin 3) :
    leftD i (component i) (inputs U U 0) = 1 := by
  let y := fun t : ℝ => inputs U (terminal U (t • singleAxis i)) 0
  have hy : y 0 = inputs U U 0 := by simp [y]
  have hd : HasDerivAt y (direction i (inputs U U 0)) 0 :=
    (hasDerivAt_const 0 (base U)).prodMk ((single_rate U i).prodMk (hasDerivAt_const _ _))
  have hh := ((component_good i).diff (p := y 0)
    (by rw [hy]; exact safe_diagonal U)).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [hy] at hh
  refine hh.unique ((hasDerivAt_id' (0:ℝ)).congr_of_eventuallyEq ?_)
  have hc : Continuous (fun t : ℝ => ‖t • singleAxis i‖) := by fun_prop
  filter_upwards [hc.continuousAt.eventually
    (gt_mem_nhds (show ‖(0:ℝ) • singleAxis i‖ < 1/384 by simp))] with t ht
  change component i (inputs U (terminal U (t • singleAxis i)) 0) = _
  rw [free_component U ht]
  simp [singleAxis]

def divergence (e : Link N) (p : Data N) :=
  ∑ j : Fin 3, leftD (e,j) (component (e,j)) p

theorem divergence_good (e : Link N) : Good (divergence e) :=
  Good.sum fun j _ => (component_good (e,j)).left _

theorem divergence_diag (U : Config N) (e : Link N) : divergence e (inputs U U 0) = 3 := by
  simp [divergence,diagonal_component]

end KS.Microscopic.Path
