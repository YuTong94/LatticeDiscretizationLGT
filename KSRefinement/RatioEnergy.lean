import KSRefinement.StationaryRate

/-!
# Two-ratio estimates for the constrained classical energy

A scaled difference of the incoming interactions is itself an array
with bounded norm. The same joint site estimate applies to it at every
order. The penalty is independent of the incoming ratio and cancels
identically in the difference of constrained energies.
-/
noncomputable section
namespace KS.Block
open Iteration Rooted Trial Axial
open Cover (Component)
open scoped Classical
variable {S : Schedule} {A : Interaction S} {X Y : ℕ → Jets} {ν : ℝ}

open Finset
variable {p : ℝ}
local instance : Fintype (Degree 5) := Fintype.ofFinite _

def Interaction.ComparedAt (A : Interaction S) (p : ℝ) : Prop :=
  ∀ d, MeshRate S p (fun m => A.atRatio m d)

theorem Interaction.ComparedAt.normalized (h : A.ComparedAt p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j l n : ℕ, ∃ v : Jets, (∀ d, ‖v d‖ ≤ C) ∧
      ∀ d, A.atRatio (j+S.k*n) d - A.atRatio (l+S.k*n) d = ((S.s:ℝ)^(-p))^n • v d := by
  choose K hk hK using fun d => h d
  refine ⟨∑ d, K d,sum_nonneg (fun d _ => hk d),fun j l n => ?_⟩
  let t := ((S.s:ℝ)^(-p))^n
  have ht : 0 < t := pow_pos (Real.rpow_pos_of_pos (zero_lt_one.trans S.large) _) n
  let w : Jets := fun d => A.atRatio (j+S.k*n) d - A.atRatio (l+S.k*n) d
  refine ⟨fun d => t⁻¹ • w d,fun d => ?_,fun d => (smul_inv_smul₀ ht.ne' (w d)).symm⟩
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ t⁻¹),inv_mul_le_iff₀ ht,mul_comm t]
  exact (hK d j l n).trans (mul_le_mul_of_nonneg_right
    (single_le_sum (f := K) (fun e _ => hk e) (mem_univ d)) ht.le)

theorem scaled_difference {v w u : Jets} {a t μ : ℝ} (hμ : 0 < μ)
    (he : ∀ d, v d - w d = a • u d) (z : Cover.Site) (U : Links) :
    scaledRoot μ t v z U - scaledRoot μ t w z U = a • scaledRoot μ t u z U := by
  rw [scaledRoot,scaledRoot,scaledRoot,← sum_sub_distrib,Finset.smul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sub,← density_sub hμ,he,Axial.value hμ,Axial.value hμ,map_smul,
    ContinuousMultilinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

end KS.Block

noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset Real
variable {p q : ℝ}

theorem site_comparison (h : A.ComparedAt p) (m : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n z x, ‖x‖ < s → AtBound m (fun y =>
      Q.cubeSite (j+S.k*n) i z y - Q.cubeSite (l+S.k*n) i z y) x (u i * ((S.s:ℝ)^(-p))^n) := by
  obtain ⟨C,hc,hC⟩ := h.normalized
  obtain ⟨s,hs,u,hu,hh⟩ := Q.plant_bound m hc
  refine ⟨s,hs,u,hu,fun i j l n z x hx => ?_⟩
  obtain ⟨v,hv,he⟩ := hC j l n
  have hb := (hh i (t := 0) (by simp) hv z x hx).smul (((S.s:ℝ)^(-p))^n)
  rw [abs_of_nonneg (by positivity : 0 ≤ ((S.s:ℝ)^(-p))^n),mul_comm _ (u i)] at hb
  exact hb.congr (Eventually.of_forall (fun y => scaled_difference (t := 0) S.positive he _ _))

theorem energy_comparison (h : A.ComparedAt p) (m : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n x, ‖x‖ < s → AtBound m (fun y =>
      Q.cubeEnergy (j+S.k*n) i y - Q.cubeEnergy (l+S.k*n) i y) x (u i * ((S.s:ℝ)^(-p))^n) := by
  obtain ⟨s,hs,u,hu,hh⟩ := Q.site_comparison h m
  refine ⟨s,hs,_,(sites_majorant k).mul hu,fun i j l n x hx => ?_⟩
  have hb := sum_sites (f := fun z y =>
    Q.cubeSite (j+S.k*n) i z y - Q.cubeSite (l+S.k*n) i z y) (fun z => hh i j l n z x hx)
  rw [← mul_assoc] at hb
  refine hb.congr (Eventually.of_forall fun y => ?_)
  change (∑ z, Q.cubeSite (j+S.k*n) i z y) + cubeNormal i k y -
    ((∑ z, Q.cubeSite (l+S.k*n) i z y) + cubeNormal i k y) = _
  rw [add_sub_add_right_eq_sub,← Finset.sum_sub_distrib]

end KS.Tile.ShellChart
