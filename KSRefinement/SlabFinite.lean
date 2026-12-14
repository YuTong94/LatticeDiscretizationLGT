import KSRefinement.SlabStationary
import KSRefinement.RootEnergy

/-!
# Finite total kinetic and magnetic energy of a point source

Split the whole cover into coarse cells and the N³ sites in each
half-open cell. The summability needed for stationarity follows
directly from the exponential bounds on the solution curves.
-/

noncomputable section
namespace KS.SlabTime
open Cover (Site Edge size cell anchor)
open Fiber (Alias)
open Real

variable {N : ℕ} {c A : ℝ} {F : Flux}

theorem site_bijective (hN : 0 < N) :
    Function.Bijective (fun p : Site × Alias N => site p.1 p.2) := by
  constructor
  · rintro ⟨z,u⟩ ⟨w,v⟩ he
    change site z u = site w v at he
    have hz := congrArg (cell N) he
    rw [cell_site hN,cell_site hN] at hz
    subst w
    have hu : anchor u = anchor v := add_left_cancel he
    refine Prod.ext rfl ?_
    funext i
    apply Fin.ext
    have hh : ((u i).val:ℤ) = (v i).val := congrFun hu i
    exact_mod_cast hh
  intro x
  have hn : 0 < (N:ℤ) := by exact_mod_cast hN
  have ha (i : Fin 3) : 0 ≤ x i % N := Int.emod_nonneg _ hn.ne'
  have hb (i : Fin 3) : (x i % N).toNat < N := by
    have := Int.emod_lt_of_pos (x i) hn
    omega
  let u : Alias N := fun i => ⟨(x i % N).toNat,hb i⟩
  have hu : anchor u = Cover.offset N x := by
    funext i
    exact Int.toNat_of_nonneg (ha i)
  refine ⟨(cell N x,u),?_⟩
  change site (cell N x) u = x
  rw [site,hu,add_comm,Cover.decompose]

def siteEquiv (hN : 0 < N) : Site × Alias N ≃ Site := Equiv.ofBijective _ (site_bijective hN)

theorem summable_repeated {X Y : Type} [Fintype Y] {f : X → ℝ} (hf : Summable f)
    (hn : ∀ x, 0 ≤ f x) : Summable (fun x : X × Y => f x.1) := by
  have ht : Summable (fun _ : Y => (1:ℝ)) := (hasSum_fintype _).summable
  simpa only [mul_one] using hf.mul_of_nonneg ht hn (fun _ => zero_le_one)

theorem summable_cell (hN : 0 < N) {f : Site → ℝ} (hf : Summable f) (hn : ∀ x, 0 ≤ f x) :
    Summable (fun x => f (cell N x)) := by
  rw [← (siteEquiv hN).summable_iff]
  have he (u : Site × Alias N) : cell N (siteEquiv hN u) = u.1 := cell_site hN u.1 u.2
  simp only [Function.comp_def,he]
  exact summable_repeated hf hn

theorem summable_radius {f : ℕ → ℝ} (hf : Summable (fun a : Edge => f (Cover.edgeRadius a)))
    (b : Edge) : Summable (fun z : Site => f (size (b.1-z))) := by
  have he : Function.Injective (fun z : Site => (b.1-z,b.2)) := by
    intro z w h
    exact sub_right_injective (congrArg Prod.fst h)
  simpa only [Function.comp_def,Cover.edgeRadius] using hf.comp_injective he

theorem summable_centered (hc : 0 < c) (b : Edge) :
    Summable (fun z : Site => exp (-exponent c * size (b.1-z))) :=
  summable_radius (f := fun n => exp (-exponent c * n))
    (Cover.summable_volume (exponent_pos hc)) b

theorem summable_weight (hc : 0 < c) (hN : 0 < N) (b : Edge) :
    Summable (weight N c b) :=
  summable_cell hN (summable_centered hc b) (fun _ => (exp_pos _).le)

theorem square_of_bound (hc : 0 < c) (hN : 0 < N) {b : Edge}
    (h : Bound (weight N c b) A F) : Square F := by
  refine Summable.of_nonneg_of_le (fun _ => kinetic_nonneg _) ?_
    ((summable_weight hc hN b).mul_left (A^2))
  intro x
  refine (le_abs_self _).trans ((mean_le _).trans ((norm_mul_le _ _).trans ?_))
  rw [← sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (h x) 2).trans ?_
  rw [mul_pow,sq (weight _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (weight_pos _ _ _ _).le
    (weight_le hc _ _ _)) (sq_nonneg _)

theorem square_spatial (hc : Short c) (hN : 0 < N) (a : Edge) : Square (spatial N c a) :=
  square_of_bound hc.1 hN (spatial_bound hc hN a)

theorem square_electric (hc : Short c) (hN : 0 < N) (a : Edge) : squareSpeed (electric N c a) :=
  ⟨square_of_bound hc.1 hN (fun x => (norm_fst_le _).trans (electric_bound hc hN a x)),
   square_of_bound hc.1 hN (fun x => (norm_snd_le _).trans (electric_bound hc hN a x))⟩

end KS.SlabTime
