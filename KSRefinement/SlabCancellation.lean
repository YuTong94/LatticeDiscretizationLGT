import KSRefinement.ClosedFamily

/-!
# The integrated energy channels kill coarse gradients

Gauge cancellation of the microscopic circulations propagates through
the entire convergent Maxwell series, including the time interpolation.
-/

noncomputable section
namespace KS.SlabTime
open Cover (Site Edge ClosedRow step)
open Fiber (Dir)

variable {N : ℕ} {c : ℝ}

theorem face_closed (hc : 0 < c) (hN : 0 < N) (x : Site) (i j : Dir) :
    ClosedRow (fun b => face N c b x i j) := by
  intro y
  have h := ((Slab.wave_gauge hc hN).closed (Slab.physical_row hc hN) (x,i,j) y).mul_left
    (N:ℝ)
  rw [mul_zero] at h
  refine h.congr_fun fun b => ?_
  simp only [face,Slab.increment,Cover.circulation,Cover.curl]
  ring

def constAdd : ℝ →+ Curve :=
  AddMonoidHom.mk' constant (fun a b => by ext; rfl)

def integrateAdd : Velocity →+ Flux := AddMonoidHom.mk' integrate integrate_add

def correctAdd (c : ℝ) : Flux →+ Velocity := AddMonoidHom.mk' (correction c) fun X Y => by
  have he := correction_sub c (X+Y) Y
  rw [add_sub_cancel_right,eq_sub_iff_add_eq] at he
  exact he.symm

theorem base_balanced (hc : 0 < c) (hN : 0 < N) : Balanced (base N c) :=
  balanced_pi.mpr fun x => (balanced_iff.mpr (face_closed hc hN x 1 2)).map constAdd

theorem endpoint_balanced (hc : 0 < c) (hN : 0 < N) : Balanced (endpoint N c) :=
  balanced_pi.mpr fun x => ((balanced_iff.mpr (face_closed hc hN x 0 1)).map constAdd).pair
    ((balanced_iff.mpr (face_closed hc hN x 0 2)).map constAdd)

theorem electric_balanced (hc : Short c) (hN : 0 < N) : Balanced (electric N c) := by
  let P := fun b => source c (base N c b) (endpoint N c b)
  have he := endpoint_balanced hc.1 hN
  have hb := base_balanced hc.1 hN
  have hp : Balanced P := (hb.add (he.map integrateAdd)).map (correctAdd c)
  have ht (n : ℕ) : Balanced (fun b => term c (P b) n) := by
    induction n with
    | zero => exact hp
    | succ n ih => exact ih.map (feedback c)
  have hs (b : Edge) := series hc (weight_control hc.1 hN b)
    (local_data hc.1 hN b).nonneg ((local_data hc.1 hN b).source_bound hc)
  have hu : Balanced (fun b => resolve c (P b)) :=
    Balanced.limit (u := fun n b => term c (P b) n) ht (fun b => (hs b).hasSum)
  exact he.add hu

theorem spatial_balanced (hc : Short c) (hN : 0 < N) : Balanced (spatial N c) :=
  (base_balanced hc.1 hN).add ((electric_balanced hc hN).map integrateAdd)

theorem channel_balanced (hc : Short c) (hN : 0 < N) (x : Site) (i : Dir) :
    Balanced (fun b => channel N c b x i) := by
  fin_cases i
  · exact (spatial_balanced hc hN).atIndex x
  · exact ((electric_balanced hc hN).atIndex x).fst
  exact ((electric_balanced hc hN).atIndex x).snd

theorem channel_closed (hc : Short c) (hN : 0 < N) (x : Site) (i : Dir) (t : Time) :
    ClosedRow (fun b => channel N c b x i t) :=
  balanced_iff.mp ((channel_balanced hc hN x i).map
    (ContinuousMap.evalCLM ℝ t).toLinearMap.toAddMonoidHom)

end KS.SlabTime
