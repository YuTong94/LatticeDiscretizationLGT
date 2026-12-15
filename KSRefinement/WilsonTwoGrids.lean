import KSRefinement.WilsonGapStability

/-!
# Early comparison for the physical paths selected by the heat tests

The prescribed restart time is the tenth root of the coarse mesh.
We keep both field representatives so their ordinary differences
and plaquette bounds can be used after the restart.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Finset Smooth Set
variable {M m : ℕ} [NeZero M] {f : Data N} {a : Vertex N} {b : Vertex M} {A B E K t τ : ℝ}
open Real
variable {Y : ℝ → Data N} {δ u : ℝ}
variable {Z : ℝ → Data M} {g : Data M} {s : ℝ}

theorem root_mesh (M : ℕ) [NeZero M] : mesh M = (mesh M^(1/10:ℝ))^10 := by
  rw [← Real.rpow_mul_natCast (mesh_pos M).le]
  norm_num

theorem linear_mismatch (h : PairData (stencil N) (stencil M) m f g A) (ha : A ≤ K) :
    mismatch m (mesh M^(1/10:ℝ)) f g ≤ K * (mesh M^(1/10:ℝ))^(17/100:ℝ) := by
  have hp := mesh_pos M
  rw [← Real.rpow_mul hp.le]
  exact h.match_bound.trans (mul_le_mul ha
    (Real.rpow_le_rpow_of_exponent_ge hp (mesh_le _) (by norm_num))
    (by positivity) (h.fine.nn.trans ha))

theorem compare_start {V : ℝ → Config N} {W : ℝ → Config M}
    (h : PairData (stencil N) (stencil M) m f g A) (ha : A ≤ K)
    (k : Scale K) (hk : comparisonCost ≤ K) (hs : Short K τ) (hδ : mesh M^(1/10:ℝ) ≤ τ)
    (hv : Evolves V ((N:ℝ)^2) 0) (hf : V 0 = links f)
    (hw : Evolves W ((M:ℝ)^2) 0) (hg : W 0 = links g) :
    ∃ (Y : ℝ → Data N) (Z : ℝ → Data M),
      Restart f g Y Z m K τ (mesh M^(1/10:ℝ)) ∧
      ∀ t ∈ Icc 0 τ, (∃ r, links (Y t) = Wilson.gauge r (V t)) ∧
        (∃ r, links (Z t) = Wilson.gauge r (W t)) := by
  have hp := mesh_pos M
  have hd : 0 < mesh M^(1/10:ℝ) := by positivity
  have ht := hd.trans_le hδ
  have hm : mesh M ≤ τ := by
    refine le_trans ?_ hδ
    exact (Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge hp (mesh_le _) (by norm_num))
  have i : Initial f K :=
    ⟨k,hs.mono (mesh_pos N).le ((mesh_order h.aligned).trans hm),h.fine.mono ha⟩
  have j : Initial g K := ⟨k,hs.mono hp.le hm,h.coarse.mono ha⟩
  obtain ⟨H,Hf,He⟩ := i.evolve hs ht hv hf
  obtain ⟨G,Gg,Ge⟩ := j.evolve hs ht hw hg
  exact ⟨H.field,G.field,⟨Hf,Gg,h.aligned,hk,hd,hδ,root_mesh _,linear_mismatch h ha⟩,
    fun t hu => ⟨⟨H.g t,He t hu⟩,⟨G.g t,Ge t hu⟩⟩⟩

end KS.SpatialFlow.Local
