import KSRefinement.TaperPatch

/-!
# Four-link use of the interior field comparison
-/
noncomputable section
namespace KS.Flat
open Axial Cube Cover Grid
open scoped Classical Matrix

variable {N T k : ℕ} [NeZero N] [NeZero T] {B V : Links}
  {F G : Source N T k → ℝ} {z : Center N T} {E d b : ℝ}

def anchorPos (N T k : ℕ) (v : Site) := position (project N T (cell (2^k) v))

theorem anchor_step (N T k : ℕ) [NeZero N] [NeZero T] (v : Site) (i : Fin 3) :
    dist (anchorPos N T k (step v i)) (anchorPos N T k v) ≤ 1 := by
  refine ((dist_project N T _ _).trans (Nat.cast_le.mpr (cell_dist (by positivity) _ _))).trans ?_
  rw [step,add_sub_cancel_left]
  have h : size (Pi.single i 1) ≤ 1 := by
    refine Finset.sup_le fun j _ => ?_
    simp only [Pi.single_apply]
    split <;> simp
  exact_mod_cast h

theorem array_near (he : 0 ≤ E) (h : ∀ i, dist (finePos N T k i) z ≤ 1 → |(F-G) i| ≤ E)
    (v : Site) (hv : dist (anchorPos N T k v) z ≤ 1) (i l : Fin 3) :
    |array F (v,i) l - array G (v,i) l| ≤ E := by
  simp only [array,inflate]
  split
  · simpa only [sub_self,abs_zero] using he
  · rename_i hn
    exact h (⟨(project (N*2^k) (T*2^k) v,i),hn⟩,l) (by
      rw [fine_center (x := v) rfl]
      exact hv)

theorem lifted_curl (x : Source N T k → ℝ) (v : Site) (i j l : Fin 3) :
    (curlMatrix N T k *ᵥ x) ((project (N*2^k) (T*2^k) v,i,j),l) =
    array x (v,i) l + array x (step v i,j) l - array x (step v j,i) l - array x (v,j) l := by
  rw [curlMatrix,matrix_action,array_eq,array_eq,array_eq,array_eq]
  have hp : Periodic (N*2^k) (T*2^k) (Flat.extend (channel x l)) := lift_periodic _
  exact congrFun (lift_read hp.curl) (v,i,j)

theorem near_angle (hp : Repeats N T V) (x : Source N T k → ℝ)
    (hm : MatchAt z 2 B V) (he : 0 ≤ E)
    (h : ∀ i, dist (finePos N T k i) z ≤ 1 → |(absoluteField V x-G) i| ≤ E)
    (v : Site) (hv : dist (anchorPos N T k v) z ≤ 1) (i l : Fin 3) :
    |angle (background N T k B x (v,i)) l - array G (v,i) l| ≤ E := by
  have hh := array_near he h v hv i l
  rw [absolute_array hp] at hh
  have hb := hm (cell (2^k) v,i) (hv.trans_lt (by norm_num))
  simpa only [background,realize,reference,hb] using hh

theorem near_curl (hp : Repeats N T V) (x : Source N T k → ℝ) (v : Site)
    (hm : MatchAt (anchorPos N T k v) 2 B V) (he : 0 ≤ E)
    (h : ∀ i, dist (finePos N T k i) (anchorPos N T k v) ≤ 1 → |(absoluteField V x-G) i| ≤ E)
    (hg : ∀ f, |(curlMatrix N T k *ᵥ G) f| ≤ b) (i j l : Fin 3) :
    |angleCurl (background N T k B x) v i j l| ≤ b + 4*E := by
  have hu := near_angle hp x hm he h v (by rw [dist_self]; norm_num)
  have hi := near_angle hp x hm he h _ (anchor_step N T k v i) j l
  have hj := near_angle hp x hm he h _ (anchor_step N T k v j) i l
  have hf := hg ((project (N*2^k) (T*2^k) v,i,j),l)
  rw [lifted_curl] at hf
  unfold angleCurl
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hf,abs_le.mp hi,abs_le.mp hj,
    abs_le.mp (hu i l),abs_le.mp (hu j l)]

theorem patch_plaquette (hp : Repeats N T V) {x : Source N T k → ℝ} (v : Site)
    (hm : MatchAt (anchorPos N T k v) 2 B V) (he : 0 ≤ E)
    (h : ∀ i, dist (finePos N T k i) (anchorPos N T k v) ≤ 1 → |(absoluteField V x-G) i| ≤ E)
    (hg : ∀ f, |(curlMatrix N T k *ᵥ G) f| ≤ b) (hx : ‖x‖ ≤ d) (hv : ∀ e, gap (V e) ≤ d)
    (hd : 4*(4*d) < Chart.width/4) (i j : Fin 3) :
    gap (face (background N T k B x) v i j) ≤ 3*((b+4*E)+4*Axial.logCost*(4*(4*d))^2) := by
  have ha (u : Site) (hu : dist (anchorPos N T k u) (anchorPos N T k v) ≤ 1) (l : Fin 3) :
      gap (background N T k B x (u,l)) ≤ 4*d := by
    have hb := hm (cell (2^k) u,l) (hu.trans_lt (by norm_num))
    have hh : background N T k B x (u,l) = background N T k V x (u,l) := by
      simp only [background,realize,reference,hb]
    rw [hh]
    exact (background_gap hv x _).trans (by linarith only [hx])
  have ho := ha v (by rw [dist_self]; norm_num)
  have hf : FaceBox (background N T k B x) v i j (4*d) :=
    ⟨ho i,ha _ (anchor_step N T k v i) j,ha _ (anchor_step N T k v j) i,ho j⟩
  exact hf.chord hd (near_curl hp x v hm he h hg i j)

end KS.Flat
