import KSRefinement.SlabCancellation

/-!
# Translation covariance of each minimizing curve
-/

noncomputable section
namespace KS.SlabTime
open Cover (Site Edge shift shift_apply shift_step)
open Fiber (Dir)

variable {N : ℕ} {c : ℝ}

theorem face_move (hc : 0 < c) (hN : 0 < N) (z : Site) (b : Edge)
    (x : Site) (i j : Dir) :
    face N c (shift z b) (N • z + x) i j = face N c b x i j := by
  have he (i j : Dir) :
      Slab.increment N c (N • z+x,i) j (shift z b) = Slab.increment N c (x,i) j b := by
    apply Complex.ofReal_injective
    rw [add_comm (N • z),Slab.increment_translate hc hN,Slab.increment_eq hc hN]
    rcases b with ⟨w,k⟩
    simp only [shift_apply,neg_add_rev,add_assoc,neg_add_cancel,add_zero]
  rw [face,face,he,he]

theorem integrate_move {z : Site} {U V : Velocity} (h : ∀ x, U (z+x) = V x) (x : Site) :
    integrate U (z+x) = integrate V x := by
  simp only [integrate,curl,← shift_step,h]

theorem correction_move (c : ℝ) {z : Site} {U V : Flux} (h : ∀ x, U (z+x) = V x) (x : Site) :
    correction c U (z+x) = correction c V x := by
  have he (i : Dir) : back (z+x) i = z + back x i := by rw [back,back,add_sub_assoc]
  simp only [correction,adjoint,he,h]

theorem term_move (c : ℝ) {z : Site} {U V : Velocity} (h : ∀ x, U (z+x) = V x)
    (n : ℕ) (x : Site) : term c U n (z+x) = term c V n x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih => exact correction_move c (integrate_move ih) x

theorem electric_move (hc : Short c) (hN : 0 < N) (z : Site) (b : Edge) (x : Site) :
    electric N c (shift z b) (N • z+x) = electric N c b x := by
  let P := fun a => source c (base N c a) (endpoint N c a)
  have ht (a : Edge) : Summable (term c (P a)) := series hc (weight_control hc.1 hN a)
    (local_data hc.1 hN a).nonneg ((local_data hc.1 hN a).source_bound hc)
  have he (y : Site) : endpoint N c (shift z b) (N • z+y) = endpoint N c b y := by
    simp only [endpoint,face_move hc.1 hN]
  have hp (y : Site) : P (shift z b) (N • z+y) = P b y := by
    apply correction_move
    intro w
    simp only [field,base,Pi.add_apply,face_move hc.1 hN,integrate_move he]
  change endpoint N c (shift z b) (N • z+x) + resolve c (P (shift z b)) (N • z+x) =
    endpoint N c b x + resolve c (P b) x
  rw [he,resolve,resolve,Pi.tsum_apply (ht _),Pi.tsum_apply (ht _)]
  exact congrArg (_ + ·) (tsum_congr (fun n => term_move c hp n x))

theorem channel_move (hc : Short c) (hN : 0 < N) (z : Site) (b : Edge)
    (x : Site) (i : Dir) :
    channel N c (shift z b) (N • z+x) i = channel N c b x i := by
  have he : spatial N c (shift z b) (N • z+x) = spatial N c b x := by
    exact congrArg₂ (· + ·) (congrArg constant (face_move hc.1 hN z b x 1 2))
      (integrate_move (electric_move hc hN z b) x)
  simp only [channel,he,electric_move hc hN]

theorem signal_move (N : ℕ) (hc : Short c) (hN : 0 < N) (z : Site) (A : Cover.Field)
    (x : Site) (i : Dir) :
    signal N c A (N • z+x) i = signal N c (A ∘ shift z) x i := by
  rw [signal,← (shift z).tsum_eq]
  exact tsum_congr (fun b => by rw [channel_move hc hN]; rfl)

theorem assigned_move (hc : Short c) (hN : 0 < N) (z : Site) (A : Cover.Field) :
    assigned N c z A = assigned N c 0 (A ∘ shift z) := by
  have he (x : Site) : signal N c A (N • z+x) = signal N c (A ∘ shift z) x :=
    funext (signal_move N hc hN z A x)
  simp only [assigned,site,he,smul_zero,zero_add]

end KS.SlabTime
