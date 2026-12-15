import KSRefinement.ShellRows
import KSRefinement.ConcreteStep

/-!
# A sufficient estimate on coordinate tensors of the global tilt
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Trial Block Grid Finset
open scoped Classical

variable {S : Schedule} {A : Interaction S} {k N T : ℕ} [NeZero N] [NeZero T]
  {δ ε ℓ θ D C c : ℝ} {U : SpaceTime N T}
  (Q : ShellChart A k)

def pairs (m : ℕ) (U : SpaceTime N T) (θ C : ℝ) :=
  ∀ j ∈ range 5, Flat.PairBound (finePos N T k) θ C 10 (Q.tilt m U j)

def values (m : ℕ) (U : SpaceTime N T) (D : ℝ) :=
  ∀ j ∈ range 5, ∀ w, |Q.tilt m U j w| ≤ (Fintype.card (Source N T k) : ℝ) * D

theorem smooth {m : ℕ}
    (h : TrimBounds Q.R Q.d δ ε Q.P.ω ℓ Q.P.u) (hd : 0 < δ)
    (hc : 2*c ≤ δ^2) (hu : U ∈ support N T c) (j n : ℕ) : ContDiff ℝ n (Q.tilt m U j) := by
  have hf := Q.center_valid m hd.le h.tolerance (Cube.belongs hd hc hu)
  exact h.global_smooth hc (readB_mem hu) hf S.positive _ j n

theorem bounded_of_pairs (hθ : 0 < θ) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m : ℕ, ∀ {U : SpaceTime N T}
      {δ ε ℓ c : ℝ}, TrimBounds Q.R Q.d δ ε Q.P.ω ℓ Q.P.u → 0 < δ →
      2*c ≤ δ^2 → U ∈ support N T c → Q.values m U D → Q.pairs m U θ C → Q.bounded m U M := by
  obtain ⟨G,hG,hg⟩ := fine_growth k (by positivity : 0 < θ/10)
  let M := max D (C * (max 1 G)^9)
  refine ⟨M,hD.trans (le_max_left ..),?_⟩
  intro N T _ _ m U δ ε ℓ c h hd hc hu hv hp
  have hg' : GrowthAt (finePos N T k) (θ/10) (max 1 G) :=
    fun z => (hg N T z).trans (le_max_right ..)
  exact shell_rows (θ := θ) (by positivity : 0 ≤ θ/10) (by norm_num; linarith) hC hg'
    (le_max_left ..) (le_max_right ..)
    (fun j hj w => (hv j hj w).trans
      (mul_le_mul_of_nonneg_left (le_max_left ..) (Nat.cast_nonneg _)))
    (fun j _ => Q.smooth h hd hc hu j 10) hp

end KS.Tile.ShellChart
