import KSRefinement.SignalNesting

/-!
# Exact propagation of the prescribed Gaussian entry

Each channel contributes its assigned energy on the intermediate
angular lift. Nest the two grids before summing over the three colors.
The resulting identity holds at every finite period including one.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology Rooted Iteration Finset
open Cover (Edge Field Component Site Child)
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {c μ : ℝ} {k m i n : ℕ} {d : Degree 5}

theorem periodic_channel (i : ℕ) (x : LogField) (a : Fin 3) :
    Flat.Periodic (i+1) (i+1) (channel (periodicProbe i x) a) := by
  rw [← channel_periodic]
  exact lift_periodic _

theorem quadratic_child (S : Schedule) (k m i : ℕ) (x : LogField) (z : Site) :
    tangentDensity S.positive (S.quadratic m) z (tangentMinimum S.c k m i x) =
      ∑ a, SlabTime.assigned (2^m) S.c z
        (Block.angular (2^m) (2^k) S.c (channel (periodicProbe i x) a)) := by
  let b := fun e => treeRow z e (tangentMinimum S.c k m i x)
  let F := fun a => Block.angular (2^m) (2^k) S.c (channel (periodicProbe i x) a)
  have hb (e) : b e = Cover.tree (Flat.move z (F e.2)) e.1 :=
    tangent_row S.short.1 k m i x z e
  have hf (a) : Slab.boundedField (F a) :=
    (Block.angular_periodic S.short.1 (by positivity) (by positivity)
      (probe_channel _ _) (periodic_channel i x a)).bounded
  have he (a) : channel b a = Cover.tree (F a ∘ Cover.shift z) := funext fun e => hb (e,a)
  have h₁ (e : Component) (h : Cover.onTree e.1) : b e = 0 := by
    rw [hb,Cover.onTree_zero _ h]
  have h₂ (a) : Cover.Tempered (channel b a) := by
    rw [he]
    exact Cover.tree_tempered (Cover.shifted_bounded (hf a) z)
  refine (SlabTime.probe_quadratic S.short (by positivity : 0 < 2^m)
    S.positive S.G.decay b h₁ h₂ _ (fun e => treeDifferential_apply z _ e)).trans ?_
  refine sum_congr rfl fun a _ => ?_
  rw [he]
  exact (SlabTime.assigned_tree S.short (by positivity) (hf a) z).symm

theorem quadratic_block (S : Schedule) (k m i : ℕ) {x : LogField} (hx : Independent x) :
    tangentBlock S.c k m i S.positive principal (S.quadratic m) x =
      form S.positive 0 Cover.radius 2 (S.quadratic (m+k)) (fun _ => periodicProbe i x) := by
  erw [tangent_children,show principal.ell = 0 from rfl,Nat.cast_zero,sub_zero,
    Real.rpow_one,quadratic_probe S (m+k) i hx]
  simp only [Trial.principal,quadratic_child]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [pow_add,← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_pow]
  exact SlabTime.assigned_nested S.short (periodic_channel i x a)

theorem quadratic_limit (S : Schedule) (k m : ℕ) {x : LogField} (hx : Independent x) :
    Tendsto (fun i => tangentBlock S.c k m i S.positive principal (S.quadratic m) x) atTop
      (𝓝 (form S.positive 0 Cover.radius 2 (S.quadratic (m+k)) (fun _ => x))) :=
  (probe_limit S.positive _ x).congr'
    (Eventually.of_forall fun i => (quadratic_block S k m i hx).symm)

end KS.Tile.ShellChart

noncomputable section
namespace KS.Block
open Iteration Rooted Trial Axial Tile Tile.ShellChart Filter Topology
open Cover (Component)
open scoped Classical
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {c μ : ℝ} {k r m i : ℕ} {d : Degree 5}

theorem gaussian_tangent (c : ℝ) (r : ℕ) : GaussianTangent c r :=
  fun {S} _ _ k _ _ m _ _ hx => quadratic_limit S k m hx.1

theorem physical_gaussian (c : ℝ) (r : ℕ) : GaussianLaw c r :=
  GaussianTangent.law (gaussian_tangent c r)

theorem InitialJets.build_orbit {v : Jets} (h : InitialJets S v) :
    ∃ μ, ∃ hp : 0 < μ, ∃ hl : μ ≤ S.μ,
    ∃ F : Interaction (S.withWeight hp hl), ∃ hF : F.Regular,
      MatchedOrbit hF ∧ ∀ e, SameTensor Cover.radius S.μ μ (v e) (F.atRatio 0 e) :=
  h.construct_of_gaussian (gaussian_tangent S.c S.k)

end KS.Block
