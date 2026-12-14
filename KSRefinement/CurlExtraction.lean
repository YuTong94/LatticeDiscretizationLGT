import KSRefinement.SlabSignals

/-!
# Local extraction of a coarse plaquette, equation (E)

Each right hand side is the sum of the exact integrated energies
assigned to the neighboring half-open coarse cells. The coefficient
depends only on the aspect ratio of the microscopic slabs.
-/

noncomputable section
namespace KS.SlabTime
open Finset
open Cover (Site Field step)
open Fiber (Dir)
open Block (surface scaledCurl neighborhood)

variable {N : ℕ} {c : ℝ} {A : Field}

def assigned (N : ℕ) (c : ℝ) (z : Site) (A : Field) :=
  cube N (fun u => power c (signal N c A (site z u)))

theorem assigned_nonneg (hc : 0 < c) (N : ℕ) (z : Site) (A : Field) :
    0 ≤ assigned N c z A :=
  div_nonneg (sum_nonneg fun _ _ => power_nonneg hc _) (by positivity)

theorem surface_power (hc : 0 < c) (hN : 0 < N) (u : Signals) (z : Site) (i j : Dir) :
    surface N z i j (nearby c u) ≤
      3 * neighborhood z N (fun x => power c (u x)) := by
  let f := fun x => power c (u x)
  have hn : ∀ x, 0 ≤ f x := fun _ => power_nonneg hc _
  have h₀ : surface N z i j f ≤ neighborhood z N f := by
    simpa only [add_zero] using Block.surface_box hN z i j
      (by simp [Cover.size] : Cover.size 0 ≤ 1) hn
  have h₁ := Block.surface_box hN z i j (size_unit 1) hn
  have h₂ := Block.surface_box hN z i j (size_unit 2) hn
  change surface N z i j (fun x => f x + f (step x 1) + f (step x 2)) ≤ 3 * neighborhood z N f
  rw [Block.surface_add,Block.surface_add]
  exact (add_le_add (add_le_add h₀ h₁) h₂).trans_eq (by ring)

theorem extraction (hc : Short c) (hN : 0 < N) (ha : Slab.boundedField A)
    (z : Site) (i : Dir) :
    Cover.curl A (z,first i,second i) ^ 2 ≤
      54 * price c * ∑ y ∈ Block.near, assigned N c (z+y) A := by
  let j := first i
  let k := second i
  let u := signal N c A
  let f := scaledCurl N (Slab.extend N c A) j k
  rw [← Block.recover_curl hc.1 hN ha]
  refine (Block.surface_sq hN z j k f).trans ?_
  have h : surface N z j k (fun x => f x ^ 2) ≤
      surface N z j k (fun x => 18 * price c * nearby c u x) :=
    Block.surface_mono fun x => face_price hc hN ha x i
  rw [Block.surface_mul] at h
  have hp := price_pos hc.1
  exact (h.trans (mul_le_mul_of_nonneg_left (surface_power hc.1 hN u z j k)
    (by positivity))).trans_eq (by
      change 18 * price c * (3 * neighborhood z N (fun x => power c (u x))) =
        54 * price c * neighborhood z N (fun x => power c (u x))
      ring)

end KS.SlabTime
