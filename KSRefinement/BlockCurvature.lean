import KSRefinement.CurvatureBox

/-!
# Uniform local curvature estimate for the nonlinear block

The proof uses the chord distance and the local axial gauge. It works
without a small field restriction, even at a vanishing total.
-/

noncomputable section
namespace KS.Binary
open Cover Axial
open Wilson (SU2)
open Block (Offset)

def Small (A : ℝ) (U : Links) := ∀ e, gap (U e) ≤ A

variable {A δ : ℝ} {U : Links} {z : Site} {r : ℕ}

theorem Small.nonneg (h : Small A U) : 0 ≤ A :=
  (gap_nonneg _).trans (h (0,0))

theorem walk_one (f : ℤ → SU2) {x : ℤ} (hx : x.natAbs ≤ 1) (ha : 0 ≤ A)
    (h : ∀ i, gap (f i) ≤ A) : gap (walk x f) ≤ A := by
  rcases (show x = 0 ∨ x = 0+1 ∨ x = 0-1 by omega) with rfl|rfl|rfl
  · simpa using ha
  · rw [walk_succ,walk_zero,one_mul]
    exact h _
  rw [walk_pred,walk_zero,one_mul,gap_inv]
  exact h _

theorem Small.path (h : Small A U) {x : Site} (hx : size x ≤ 1) (z : Site) :
    gap (Axial.path z U x) ≤ 3*A := by
  have he (i : Fin 3) (f : ℤ → Edge) :
      gap (walk (x i) (fun t => U (f t))) ≤ A :=
    walk_one _ ((coord_le _ _).trans hx) h.nonneg (fun _ => h _)
  unfold Axial.path
  refine (gap_mul _ _).trans ((add_le_add ((gap_mul _ _).trans
    (add_le_add (he 0 (fun t => (z+point t 0 0,0)))
      (he 1 (fun t => (z+point (x 0) t 0,1)))))
    (he 2 (fun t => (z+point (x 0) (x 1) t,2)))).trans_eq (by ring))

theorem Small.connector (h : Small A U) (z : Site) (b : Offset) :
    gap (Binary.connector U z b) ≤ 3*A := h.path (offset_le b) _

theorem Small.words (h : Small A U) (e : Edge) (b : Offset) :
    gap (Binary.words U e b) ≤ 8*A := by
  rw [Binary.words,first,second]
  refine (gap_mul _ _).trans ((add_le_add ((gap_mul _ _).trans
    (add_le_add ((gap_mul _ _).trans (add_le_add (h.connector e.1 b) (h _))) (h _)))
    ((gap_inv _).trans_le (h.connector (step e.1 e.2) b))).trans_eq (by ring))

theorem Small.raw (h : Small A U) : Small (16*A) (Binary.raw U) :=
  fun e => (Block.raw_gap (h.words e)).trans_eq (by ring)

theorem Small.centered (h : Small A U) : Small (28*A) (Binary.centered U) := by
  intro e
  have hf (x : Site) : gap (frame U x) ≤ 2*(3*A) := Block.raw_gap (h.connector x)
  rw [centered_raw,Axial.gauge,Pi.inv_apply,Pi.inv_apply,inv_inv]
  refine (gap_mul _ _).trans ((add_le_add ((gap_mul _ _).trans (add_le_add
    ((gap_inv _).trans_le (hf _)) (h.raw e))) (hf _)).trans_eq (by ring))

def cut (z : Site) (r : ℕ) (U : Links) : Links :=
  fun e => if size (e.1-z) ≤ r then U e else 1

theorem cut_small (h : FlatBox z r δ U) (hn : 0 ≤ δ) :
    Small (2*r*δ) (cut z r (Axial.gauge (treeFrame z U) U)) := by
  intro e
  rw [cut]
  split
  · exact h.gauged hn e ‹_›
  rw [gap_one]
  positivity

theorem cut_eq {E : Type} {f : Links → E} (h : Within z r f) (U : Links) :
    f U = f (cut z r U) :=
  h _ _ (fun _ he => (ite_eq_left he).symm)

theorem raw_face_reach (x : Site) (i j : Fin 3) :
    Within (2 • x) 5 (fun U => face (raw U) x i j) := by
  intro U V h
  have he (b c : Fin 3) : raw U (step x b,c) = raw V (step x b,c) :=
    move_reach (raw_reach (step x b,c)) (twice_le x b) le_rfl U V h
  have hf (b : Fin 3) : raw U (x,b) = raw V (x,b) :=
    (raw_reach (x,b)).mono (by decide : 3 ≤ 5) U V h
  change face (raw U) x i j = face (raw V) x i j
  rw [face,face,he,he,hf,hf]

theorem raw_face_gap (h : FlatBox (2 • z) 5 δ U) (hn : 0 ≤ δ) (i j : Fin 3) :
    gap (face (raw U) z i j) ≤ 640 * δ := by
  let V := Axial.gauge (treeFrame (2 • z) U) U
  have hh : gap (face (raw V) z i j) = gap (face (raw U) z i j) := by
    unfold V
    rw [raw_gauge,face_gauge,gap_conj]
  have he : face (raw V) z i j = face (raw (cut (2 • z) 5 V)) z i j :=
    cut_eq (raw_face_reach z i j) V
  have ha : Small (16*(2*(5:ℕ)*δ)) (raw (cut (2 • z) 5 V)) := (cut_small h hn).raw
  rw [← hh,he]
  refine (face_gap _ _ _ _).trans ((add_le_add
    (add_le_add (add_le_add (ha _) (ha _)) (ha _)) (ha _)).trans_eq ?_)
  push_cast
  ring

theorem raw_regular (h : Axial.Regular δ U) (hn : 0 ≤ δ) : Axial.Regular (640*δ) (raw U) :=
  fun _ i j => raw_face_gap (fun _ _ => h _) hn i j

end KS.Binary
