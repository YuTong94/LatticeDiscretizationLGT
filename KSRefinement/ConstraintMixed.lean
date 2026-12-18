import KSRefinement.ParametricWords

/-!
# Higher variations of the grouped equation on the cover

The mixed derivative is evaluated by introducing one real parameter
for each direction. Its value is continuous at every configuration
in the common small-curvature box.
-/
noncomputable section
namespace KS.Flat
open Axial Cover Cube Smooth Wilson Filter Topology Finset
open scoped Classical

abbrev MixedData (n : ℕ) := Links × Coordinates × (Fin n → Coordinates)

def displace {n : ℕ} (X : Coordinates) (Y : Fin n → Coordinates) (t : Fin n → ℝ) :=
  X + ∑ i, t i • Y i

@[simp] theorem displace_zero {n : ℕ} (X : Coordinates) (Y : Fin n → Coordinates) :
    displace X Y 0 = X := by simp [displace]

variable {n : ℕ} {r : ℝ} {p : MixedData n}

theorem mixed_base (m : ℕ) (e : Edge) :
    Parametric m (fun q : MixedData n =>
      fun t => displace q.2.1 q.2.2 t e) p := by
  have h (j : Fin n) : Parametric m
      (fun q : MixedData n => fun t : Fin n → ℝ => t j • q.2.2 j e) p := by
    have ha : Parametric m (fun _ : MixedData n => fun t : Fin n → ℝ => t j) p :=
      Parametric.variable_map (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt
    have hb : Parametric m (fun q : MixedData n => fun _ : Fin n → ℝ => q.2.2 j e) p :=
      Parametric.const (by fun_prop)
    exact (ha.pair hb).comp (g := fun x : ℝ × Color => x.1 • x.2)
      (contDiff_fst.smul contDiff_snd).contDiffAt
  have hc : Parametric m (fun q : MixedData n => fun _ : Fin n → ℝ => q.2.1 e) p :=
    Parametric.const (by fun_prop)
  simp only [displace,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
  exact hc.add (Parametric.sum univ (fun j (q : MixedData n) (t : Fin n → ℝ) => t j • q.2.2 j e) h)

theorem mixed_family (m s : ℕ) :
    WordFamily m (fun q : MixedData n => fun t => realize s q.1 (displace q.2.1 q.2.2 t)) p := by
  intro e
  have hr : WordLink m (fun q : MixedData n => fun t => rotate (displace q.2.1 q.2.2 t e)) p :=
    (mixed_base m e).comp (show ContDiffAt ℝ m (fun x => (rotate x : Q)) _ from rotate_smooth m _)
  exact hr.mul (WordLink.const (((continuous_apply e).comp
    ((reference_continuous s).comp continuous_fst)).continuousAt))

def mixed (k : ℕ) (q : MixedData n) (e : Edge) (i : Fin 3) :=
  iteratedFDeriv ℝ n
    (fun t => constraint k q.1 (displace q.2.1 q.2.2 t) e i) 0 unit

theorem mixed_continuous (k : ℕ) (hb : Axial.Regular r p.1) (hx : InBox r p.2.1)
    (hr : 0 ≤ r) (hs : 48*(640^k*(12*r+r)) < 1) (e : Edge) (i : Fin 3) :
    ContinuousAt (fun q : MixedData n => mixed k q e i) p := by
  have he : Axial.Regular (12*r+r) (realize (2^k) p.1 (displace p.2.1 p.2.2 0)) := by
    rw [displace_zero]
    exact realize_regular (by positivity) hb hr hx
  have hw := (mixed_family (p := p) (n+1) (2^k)).group k
    (fun j hj => Binary.total_group k he (by positivity) hs j hj.le)
  have hd : WordLink (n+1) (fun q : MixedData n => fun _ : Fin n → ℝ => q.1 e) p :=
    WordLink.const (by fun_prop)
  exact (((hw e).mul hd.inv).angle i).higher unit

def moveMixed (k : ℕ) (v : Site) (q : MixedData n) : MixedData n :=
  (Binary.translate v q.1,moveBy ((2^k:ℕ) • v) q.2.1,
    fun j => moveBy ((2^k:ℕ) • v) (q.2.2 j))

theorem mixed_move (k : ℕ) (v : Site) (q : MixedData n) (e : Edge) (i : Fin 3) :
    mixed k (moveMixed k v q) e i = mixed k q (shift v e) i := by
  have hd (t : Fin n → ℝ) :
      displace (moveMixed k v q).2.1 (moveMixed k v q).2.2 t =
        moveBy ((2^k:ℕ) • v) (displace q.2.1 q.2.2 t) := by
    funext a
    simp only [moveMixed,displace,moveBy,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
  simp only [mixed,hd]
  simp only [moveMixed,constraint_move]
  rfl

end KS.Flat
