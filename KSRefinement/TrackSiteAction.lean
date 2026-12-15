import KSRefinement.TrackInvariant
import KSRefinement.TrackUniform

/-!
# Signed heat coefficients at a spatial vertex

Use the two outgoing kinetic energies and the positive plaquette
based at the vertex. Their sum is the solved action and each term
transforms invariantly, without averaging over the volume.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Filter Topology Set Real Finset Metric Function Decay Smooth
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N M : ℕ} [NeZero N] [NeZero M] {x z : Vertex N} {y w : Vertex M}
  {p : Data N} {q : Data M} {R r s t A B C D η θ β : ℝ} {n k : ℕ}
  {e l : Link N} {i : Fin 2} {j : Fin 3}
variable {a b : Plane}
variable {F G : SiteFn}

def kineticLink (i : Fin 2) : SiteFn :=
  fun _ _ x p => mean (dot (run p (x,i)) (run p (x,i)))

def siteMagnetic : SiteFn := fun _ _ x => faceMean x

def siteAction (c : ℝ) : SiteFn :=
  fun N _ x p => 2/c * (∑ i : Fin 2, kineticLink i N x p) + 4*c * siteMagnetic N x p

def density (c : ℝ) : ℕ → SiteFn
  | 0 => siteAction c
  | k+1 => fun N _ x p => -(c^k) * siteTotal k N x p

theorem kinetic_local (i : Fin 2) : Local (kineticLink i) := by
  constructor
  · intro r _ n
    refine ⟨max 1 (2^n * runCost n * runCost n),le_max_left ..,?_⟩
    intro N _ p hp x
    have h := (hp.within.run_jet n).proj (x,i)
    exact ((dot_jet h h).contraction mean mean_le).mono (le_max_right ..)
  intro r _
  refine ⟨pathRate,2,pathRate_pos,by norm_num,?_⟩
  intro N M _ _ x y p q R hp hq hR _ hm
  have hu := (hm.velocity hp.within hq.within hR).center (by positivity) i
  have ha := (norm_le_pi_norm (run p) (x,i)).trans
    (hp.within.small.le.trans (by norm_num : (1:ℝ)/32 ≤ 1))
  have hb : ‖starCurve (run q (y,i))‖ ≤ 1 :=
    (norm_star _).le.trans ((norm_le_pi_norm (run q) (y,i)).trans
      (hq.within.small.le.trans (by norm_num)))
  have hd : ‖starCurve (run p (x,i))-starCurve (run q (y,i))‖ ≤ exp (-pathRate*R) := by
    rw [← map_sub]; exact (norm_star _).le.trans hu
  rw [kineticLink,kineticLink,← Real.norm_eq_abs,← map_sub,dot_rep,dot_rep,← map_sub]
  exact (mean_le _).trans ((realCurve_le _).trans
    ((product_change ha hb hu hd).trans_eq (by rw [mul_one])))

theorem magnetic_local : Local siteMagnetic := by
  constructor
  · intro r _ n
    exact ⟨max 1 (squareCost n (moveCost n)),le_max_left ..,fun _ _ _ hp x =>
      (hp.within.faceMean_jet n x).mono (le_max_right ..)⟩
  intro r _
  refine ⟨pathRate,32*planeCost,pathRate_pos,by linarith only [planeCost_lower],?_⟩
  intro N M _ _ x y p q R hp hq hR _ hm
  rw [siteMagnetic,siteMagnetic,faceMean,faceMean,← Real.norm_eq_abs,← map_sub]
  exact (mean_le _).trans (hm.face_change hp.within hq.within hR)

theorem density_local (c : ℝ) (l : ℕ) : Local (density c l) := by
  cases l with
  | zero =>
    exact ((Local.const (2/c)).mul (Local.sum (s := univ) (f := kineticLink)
      (fun i _ => kinetic_local i))).add ((Local.const (4*c)).mul magnetic_local)
  | succ k => exact (Local.const (-(c^k))).mul (siteTotal_local k)

theorem density_invariant (c : ℝ) (l : ℕ) (x : Vertex N) :
    Invariant (density c l N x) := by
  intro p hp g
  cases l with
  | zero =>
    simp only [density,siteAction,siteMagnetic,kineticLink,faceMean,hp.domain.spin_move,
      hp.domain.spin_run,spin_square,spin_dot]
  | succ k =>
    exact congrArg ((-(c^k)) * ·) (sum_congr (s₁ := univ) rfl fun i _ =>
      layer_invariant k (x,i) hp g)

theorem action_sum {c : ℝ} (hc : 0 < c) (U W : Config N) :
    action U c W = ∑ x, siteAction c N x (inputs U W c) := by
  let p := inputs U W c
  change (2 * mean (kinetic (run p)) + 4*c^2*mean (spatial (move p))) / c = _
  simp only [kinetic,pairing,spatial,Fintype.sum_prod_type,map_sum,siteAction,
    kineticLink,siteMagnetic,faceMean,sum_add_distrib,← mul_sum]
  unfold p
  field_simp
  ring

theorem Interior.energy_sum {c : ℝ} {U W : Config N} (h : Interior U W c) (hc : 0 < c)
    (l : ℕ) : (WKB.Fields.energies c fields).energy U W l =
      ∑ x, density c l N x (inputs U W c) := by
  cases l with
  | zero =>
    change (fields U).action U c W = _
    rw [h.action_eq]
    exact action_sum hc U W
  | succ k =>
    change -(fields U).coeff U k c W = _
    rw [h.coeff_eq,coeff,normalized_sum]
    simp only [sumSites,density,neg_mul,mul_sum,sum_neg_distrib]

end KS.Microscopic.Path
