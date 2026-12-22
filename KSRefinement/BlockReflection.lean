import KSRefinement.CoordinateMirror

/-!
# Covariance of every dyadic iterate under coordinate reflections

In the reversed case the second fine link becomes the first. All
operations on the sums include the prescribed value at zero.
-/

noncomputable section
namespace KS.Binary
open Cover Axial
open Block (Offset)

variable {s : Signs} {i : Fin 3}

theorem words_forward (hs : s i = false) (U : Links) (z : Site) (b : Offset) :
    words (reverse s U) (z,i) b = words U (mirror s z,i) (perm s b) := by
  simp only [words,first,second,reverse_connector,reverse,hs,Bool.false_eq_true,ite_false,
    mirror_step _ hs,mirror_base]

theorem words_backward (hs : s i = true) (U : Links) (z : Site) (b : Offset) :
    words (reverse s U) (z,i) b = (words U (mirror s (step z i),i) (perm s b))⁻¹ := by
  have h := mirror_back (step (base z b) i) hs
  rw [base_step,mirror_base] at h
  simp only [words,first,second,reverse_connector,reverse,hs,ite_true,mirror_back z hs,
    base_step,mirror_base,h]
  group

theorem reverse_raw (s : Signs) (U : Links) : raw (reverse s U) = reverse s (raw U) := by
  funext e
  rcases e with ⟨z,i⟩
  cases hs : s i
  · simp only [reverse,hs,Bool.false_eq_true,ite_false,raw]
    rw [← perm_raw s (words U (mirror s z,i))]
    exact congrArg Block.raw (funext (words_forward hs U z))
  change Block.raw _ = if s i then (Block.raw (words U (mirror s (step z i),i)))⁻¹ else _
  rw [ite_eq_left hs,← perm_raw s (words U (mirror s (step z i),i)),← Block.raw_inverse]
  exact congrArg Block.raw (funext (words_backward hs U z))

theorem reverse_frame (s : Signs) (U : Links) (z : Site) :
    frame (reverse s U) z = frame U (mirror s z) := by
  rw [frame,frame,← perm_raw s (connector U (mirror s z))]
  exact congrArg Block.raw (funext (reverse_connector s z U))

theorem reverse_gauge (s : Signs) (U : Links) (g : Frame) :
    reverse s (Axial.gauge g U) = Axial.gauge (g ∘ mirror s) (reverse s U) := by
  funext e
  rcases e with ⟨z,i⟩
  cases hs : s i
  · simp [reverse,Axial.gauge,hs,mirror_step _ hs]
  simp [reverse,Axial.gauge,hs,mirror_back z hs,mul_assoc]

theorem reverse_centered (s : Signs) (U : Links) :
    centered (reverse s U) = reverse s (centered U) := by
  rw [centered_raw,centered_raw,reverse_gauge,reverse_raw]
  have hf : frame (reverse s U) = frame U ∘ mirror s := funext (reverse_frame s U)
  rw [hf]
  rfl

/-- The affine pullback at v + mirror s x, with oriented edges. -/
def act (s : Signs) (v : Site) (U : Links) := reverse s (translate v U)

theorem act_iterate {F : Links → Links}
    (ht : ∀ v U, F (translate (2 • v) U) = translate v (F U))
    (hr : ∀ s U, F (reverse s U) = reverse s (F U))
    (s : Signs) (k : ℕ) (v : Site) (U : Links) :
    F^[k] (act s ((2^k:ℕ) • v) U) = act s v (F^[k] U) := by
  have he (m : ℕ) (V : Links) : F^[m] (reverse s V) = reverse s (F^[m] V) := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [Function.iterate_succ_apply',ih,hr]
  rw [act,he,translate_iterate ht,act]

theorem raw_reflections (s : Signs) (k : ℕ) (v : Site) (U : Links) :
    raw^[k] (act s ((2^k:ℕ) • v) U) = act s v (raw^[k] U) :=
  act_iterate translate_raw reverse_raw s k v U

def plane (s : Signs) (z : Site) := act s (z - mirror s z)

theorem raw_plane (s : Signs) (k : ℕ) (z : Site) (U : Links) :
    raw^[k] (plane s ((2^k:ℕ) • z) U) = plane s z (raw^[k] U) := by
  rw [plane,mirror_smul,← smul_sub,raw_reflections,plane]

end KS.Binary
