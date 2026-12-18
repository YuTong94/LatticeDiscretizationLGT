import KSRefinement.TrackLocalAlgebra

/-!
# Locality of the left derivative at a marked site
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

theorem Fits.inserted (h : Fits N M R) (x : Vertex N) (y : Vertex M) (i : Fin 2)
    (ha : ‖a‖ ≤ R) (v : Quat) :
    Match x y R (Path.atLink (Path.advance x a,i) v) (Path.atLink (Path.advance y a,i) v) := by
  rw [atLink_at,atLink_at]
  refine ⟨fun _ _ _ => rfl,?_,rfl⟩
  intro b hb l
  simp only [place_at,Prod.mk.injEq,h.equal x y hb ha]

theorem Fits.at_center (h : Fits N M R) (x : Vertex N) (y : Vertex M) (i : Fin 2)
    (hR : 0 ≤ R) (v : Quat) :
    Match x y R (atLink (x,i) v) (atLink (y,i) v) := by
  simpa only [advance_zero] using h.inserted x y i (a := 0) (by rwa [norm_zero]) v

theorem Match.direction (h : Match x y R p q) (hf : Fits N M R) (hR : 0 ≤ R)
    (i : Fin 2) (j : Fin 3) :
    Match x y R (Path.direction ((x,i),j) p) (Path.direction ((y,i),j) q) := by
  rw [← atLink_gen,← atLink_gen]
  simp only [h.final.center hR]
  exact hf.at_center x y i hR _

theorem Within.terminal_le (h : Within p) (e : Link N) : ‖p.2.1 e‖ ≤ 2 :=
  (norm_le_pi_norm _ e).trans ((norm_fst_le p.2).trans ((norm_snd_le p).trans h.bound))

theorem Within.dir_le (h : Within p) (e : Link N) (j : Fin 3) :
    ‖direction (e,j) p‖ ≤ 2 := by
  rw [← atLink_gen]
  refine (atLink_le _ _).trans ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Axial.gen_norm _)).trans (h.terminal_le _)

def markD (i : Fin 2) (j : Fin 3) (F : SiteFn) : SiteFn :=
  fun N _ x => leftD ((x,i),j) (F N x)

theorem Local.left (h : Local F) (i : Fin 2) (j : Fin 3) : Local (markD i j F) := by
  constructor
  · intro r hr n
    obtain ⟨C,_,hj⟩ := h.jets hr (n+1)
    exact ⟨max 1 (2^n*C*directionCost n),le_max_left ..,fun _ _ _ hp x =>
      (leftD_bound hp.within (hj hp x) ((x,i),j)).mono (le_max_right ..)⟩
  intro r hr
  obtain ⟨η,C,hη,hc,hd⟩ := h.direction hr
  refine ⟨η,C,hη,hc,?_⟩
  intro N M _ _ x y p q R hp hq hR hf hm
  exact hd.exact hp hq hR hf hm (hm.direction hf hR i j)
    (hp.within.dir_le _ _) (hq.within.dir_le _ _)

def siteMomentum (i : Fin 2) (j : Fin 3) : SiteFn :=
  fun _ _ x => component ((x,i),j)

theorem momentum_difference (h : Match x y R p q) (hp : Within p) (hq : Within q)
    (hR : 0 ≤ R) (i : Fin 2) (j : Fin 3) :
    |siteMomentum i j N x p - siteMomentum i j M y q| ≤ 4 * exp (-pathRate * R) := by
  have hh : ‖momentum p (x,i) - momentum q (y,i)‖ ≤ exp (-pathRate*R) :=
    ((run p (x,i)-run q (y,i)).norm_coe_le_norm 1).trans
      ((h.velocity hp hq hR).center (by positivity) i)
  change |Flat.componentL j (momentum p (x,i) * star (p.2.1 (x,i))) -
    Flat.componentL j (momentum q (y,i) * star (q.2.1 (y,i)))| ≤ _
  rw [h.final.center hR,← map_sub,← sub_mul,Flat.componentL_eq]
  refine (Axial.tangent_le j _).trans ?_
  rw [norm_mul,norm_star]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul hh (hq.terminal_le _) (norm_nonneg _) (exp_pos _).le) zero_le_two).trans_eq
    (by ring)

theorem momentum_local (i : Fin 2) (j : Fin 3) : Local (siteMomentum i j) := by
  constructor
  · intro r _ n
    exact ⟨max 1 (componentCost n),le_max_left ..,fun _ _ _ hp x =>
      (hp.within.component_jet ((x,i),j) n).mono (le_max_right ..)⟩
  intro r _
  refine ⟨pathRate,4,pathRate_pos,by norm_num,?_⟩
  intro N M _ _ x y p q R hp hq hR _ hm
  exact momentum_difference hm hp.within hq.within hR i j

def siteSeed (i : Fin 2) : SiteFn := fun _ _ x => seed (x,i)

theorem seed_local (i : Fin 2) : Local (siteSeed i) :=
  (Local.const (-(1/2:ℝ))).mul (Local.sum (s := univ)
    (f := fun j => markD i j (siteMomentum i j)) (fun j _ => (momentum_local i j).left i j))

end KS.Microscopic.Path
