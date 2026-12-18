import KSRefinement.PeriodicCenter

/-!
# Joint site estimates and the volume of a cubic period

A factor equal to the number of fine sites is harmless for the
finite-period majorants. The auxiliary normal term is kept separate
because it does not occur in the rooted classical output.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset

abbrev CubeSite (i k : ℕ) := Point ((i+1)*2^k) ((i+1)*2^k)

def cubeSite (m i : ℕ) (z : CubeSite i k) (p : LogField × CubeSlice i k) :=
  Q.siteEnergy m (cubeInput i p.1) z p.2

def cubeNormal (i k : ℕ) (p : LogField × CubeSlice i k) :=
  Decay.normalEnergy (baseMatrix (i+1) (i+1) k (coarseField (readB (cubeInput i p.1)))) p.2

def SiteBoundsOnCubes (n : ℕ) (s : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ m i z x, ‖x‖ < s → AtBound n (Q.cubeSite m i z) (x,Q.cubeCenter m i x) (u i)

theorem sites_majorant (k : ℕ) : Subexponential (fun i => sites (i+1) (i+1) k) := by
  have h := (Subexponential.index.add (Subexponential.const zero_le_one)).mul
    (Subexponential.const (by positivity : 0 ≤ (2:ℝ)^k))
  simp only [sites,Grid.count,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  exact (h.mul h).mul h

theorem sum_sites {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : ℕ} {f : CubeSite i k → E → ℝ} {x : E} (he : ∀ z, AtBound n (f z) x C) :
    AtBound n (fun y => ∑ z, f z y) x (sites (i+1) (i+1) k * C) := by
  have h := AtBound.sum (s := univ) (u := f) (a := fun _ => C) (fun z _ => he z)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using! h

theorem cube_energy_bound {v : ℕ → ℝ} (hf : Q.SiteBoundsOnCubes n s u)
    (hv : ∀ m i x, ‖x‖ < s → AtBound n (cubeNormal i k) (x,Q.cubeCenter m i x) (v i)) :
    Q.EnergyBoundsOnCubes n s (fun i => sites (i+1) (i+1) k * u i + v i) := by
  intro m i x hx
  exact (sum_sites (f := Q.cubeSite m i) (fun z => hf m i z x hx)).add (hv m i x hx)

def CenterBoundsOnCubes (n : ℕ) (s : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ m i x, ‖x‖ < s → AtBound n (Q.cubeCenter m i) x (u i)

theorem center_of_sites {v : ℕ → ℝ} (hs : 0 < s) (hr : s ≤ Q.P.σ/2/12)
    (hu : Subexponential u) (hv : Subexponential v)
    (hf : Q.SiteBoundsOnCubes (n+2) s u)
    (hg : ∀ m i x, ‖x‖ < s → AtBound (n+2) (cubeNormal i k) (x,Q.cubeCenter m i x) (v i)) :
    ∃ w : ℕ → ℝ, Subexponential w ∧ Q.CenterBoundsOnCubes (n+1) s w := by
  refine ⟨_,Q.center_majorant hs (((sites_majorant k).mul hu).add hv) (n+1),?_⟩
  intro m i x hx
  exact Q.cube_center_bound hr (Q.cube_energy_bound hf hg) m i hx

end KS.Tile.ShellChart
