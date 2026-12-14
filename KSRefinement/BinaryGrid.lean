import KSRefinement.BinaryLocal

/-!
# Exact dyadic endpoints of periodic histories

First lift a finite configuration, then apply the required number of raw
steps, and finally sample on the new grid. The lift of the result agrees
even outside the sampling box, so no boundary convention is needed when
composing two such maps.
-/

noncomputable section
namespace KS
open Cover Axial Binary Trial

namespace Grid

variable {N T : ℕ}

theorem project_sub (N T : ℕ) (x y : Site) :
    project N T (x-y) = project N T x - project N T y := by
  rw [eq_sub_iff_add_eq,← project_add,sub_add_cancel]

theorem project_smul {v : Site} (h : project N T v = 0) (s : ℕ) :
    project (N*s) (T*s) (s • v) = 0 := by
  have aux {n : ℕ} {x : ℤ} (hx : (x : ZMod n) = 0) : ((s • x:ℤ) : ZMod (n*s)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,nsmul_eq_mul,Nat.cast_mul,mul_comm (n:ℤ)]
    exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx)
  exact Prod.ext (aux (congrArg Prod.fst h)) (Prod.ext
    (aux (congrArg (fun p => p.2.1) h)) (aux (congrArg (fun p => p.2.2) h)))

theorem Repeats.translate {U : Links} (hu : Repeats N T U) {v : Site} (hv : project N T v = 0) :
    Binary.translate v U = U := by
  funext e
  rcases e with ⟨x,i⟩
  exact hu (v+x) x (by rw [project_add,hv,zero_add]) i

theorem of_translate {U : Links} (h : ∀ v, project N T v = 0 → translate v U = U) :
    Repeats N T U := by
  intro x y he i
  have hh := congrFun (h (x-y) (by rw [project_sub,he,sub_self])) (y,i)
  simpa only [translate,shift_apply,sub_add_cancel] using hh

theorem Repeats.iterate {F : Links → Links}
    (hf : ∀ v U, F (Binary.translate (2 • v) U) = Binary.translate v (F U)) {k : ℕ} {U : Links}
    (hu : Repeats (N*2^k) (T*2^k) U) : Repeats N T (F^[k] U) := by
  apply of_translate
  intro v hv
  rw [← translate_iterate hf,hu.translate (project_smul hv _)]

theorem Repeats.between {F : Links → Links}
    (hf : ∀ v U, F (Binary.translate (2 • v) U) = Binary.translate v (F U)) {n i : ℕ} (hi : i ≤ n)
    {U : Links} (hu : Repeats (N*2^n) (T*2^n) U) :
    Repeats (N*2^i) (T*2^i) (F^[n-i] U) := by
  apply Repeats.iterate hf
  rw [mul_assoc,mul_assoc,← pow_add,Nat.add_sub_of_le hi]
  exact hu

end Grid
namespace Binary
variable {N T n i j : ℕ}

def endpoint (N T n i : ℕ) (U : States N T n) : States N T i :=
  Grid.sample _ _ (raw^[n-i] (Grid.lift U))

set_option synthInstance.maxSize 512 in
theorem measurable_endpoint (N T n i : ℕ) [NeZero N] [NeZero T] :
    Measurable (endpoint N T n i) :=
  (Grid.continuous_sample _ _).measurable.comp
    ((measurable_raw.iterate (n-i)).comp Grid.continuous_lift.measurable)

variable [NeZero N] [NeZero T]

theorem lift_endpoint (hi : i ≤ n) (U : States N T n) :
    Grid.lift (endpoint N T n i U) = raw^[n-i] (Grid.lift U) :=
  Grid.lift_sample (Grid.Repeats.between translate_raw hi (Grid.repeats U))

@[simp] theorem endpoint_refl (U : States N T n) : endpoint N T n n U = U := by
  simp [endpoint]

theorem endpoint_comp (hi : i ≤ n) (hj : j ≤ i) (U : States N T n) :
    endpoint N T i j (endpoint N T n i U) = endpoint N T n j U := by
  apply Grid.lift_injective
  rw [lift_endpoint hj,lift_endpoint hi,lift_endpoint (hj.trans hi),
    ← Function.iterate_add_apply,show i-j+(n-i) = n-j by omega]

end Binary
end KS
