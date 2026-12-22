import KSRefinement.RealTime.Circle
import KSRefinement.RealTime.EuclideanWords

/-!
# Encoding any retained grid on the microscopic time circle
-/
noncomputable section
namespace KS.RealTime.Arc
variable {α I X Y : Type}

def delay : ℕ → Code α → Code α
  | 0,p => p
  | n+1,p => none::delay n p

def encode (b k : ℕ) : EndList α → Code α
  | [] => delay k []
  | (a,j)::l => delay (j*b) (some a :: encode b k l)

theorem edges_delay (n : ℕ) (p : Code α) : edges (delay n p) = edges p + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [delay,edges,ih]; rfl

theorem edges_encode (b k : ℕ) (l : EndList α) :
    edges (encode b k l) = (steps l)*b + (k+1) := by
  induction l with
  | nil => simp [encode,steps,edges_delay,edges,add_comm]
  | cons p l ih => rw [encode,edges_delay,edges,ih,steps,add_mul]; omega

theorem eval_delay {K : X → X → ℝ} {f : α → X → ℝ} {c : ℝ} {x : I → X}
    {p : Code α} {e : ℕ → I} (n : ℕ)
    (h : eval K f p (fun i => e (i+n)) x = c * line K (edges p) (fun i => e (i+n)) x) :
    eval K f (delay n p) e x = c * line K (edges (delay n p)) e x := by
  induction n generalizing e with
  | zero => exact h
  | succ n ih =>
    rw [delay,eval,edges,line_succ,ih (e := next e) h]
    ring

variable [MeasurableSpace Y]

theorem eval_encode (K : X → X → ℝ) (f : α → X → ℝ) (b k : ℕ) (l : EndList α)
    (x : I → X) (F : Samples α Y) (y : Y) (s t : ℤ) (e : ℕ → I)
    (he : ∀ a (i : ℕ), f a (x (e (i*b))) = F.read a (t+s*i) y) :
    eval K f (encode b k l) e x =
      F.side s l t y * line K (edges (encode b k l)) e x := by
  induction l generalizing e t with
  | nil =>
    rw [encode]
    apply eval_delay
    simp [Samples.side,eval,line,edges]
  | cons p l ih =>
    rw [encode]
    apply eval_delay
    let d := fun i => e (i+p.2*b)
    have hd (a : α) (i : ℕ) : f a (x (d (i*b))) = F.read a (t+s*p.2+s*i) y := by
      unfold d
      rw [← add_mul,he,Nat.cast_add]
      congr 1
      ring
    rw [eval,edges,ih _ d hd,Samples.side,zero_add,he,mul_assoc]

variable {T : ℕ}

def sample (f : α → X → ℝ) (b : ℕ) (l : EndList α) (s : ℤ)
    (x : ZMod T → X) : ℝ :=
  match l with
  | [] => 1
  | (a,j)::r => f a (x ((s:ZMod T)*↑(j*b))) *
      sample f b r s (fun t => x (t + (s:ZMod T)*↑(j*b)))

theorem read_sample (f : α → X → ℝ) (b : ℕ) (l : EndList α) (s t : ℤ)
    (x : ZMod T → X) (F : Samples α Y) (y : Y)
    (hf : ∀ a (i : ℤ), F.read a i y = f a (x ((i:ZMod T)*(b:ZMod T)))) :
    F.side s l t y = sample f b l s (fun u => x (u + (t:ZMod T)*(b:ZMod T))) := by
  induction l generalizing t with
  | nil => rfl
  | cons p l ih =>
    rw [Samples.side,hf,ih,sample.eq_def f b (p::l)]
    push_cast
    simp only [add_mul,mul_assoc,add_comm,add_left_comm]

theorem sample_cont [TopologicalSpace X] {f : α → X → ℝ} (hf : ∀ a, Continuous (f a))
    (b : ℕ) (l : EndList α) (s : ℤ) :
    Continuous (sample (T := T) f b l s) := by
  induction l with
  | nil => exact continuous_const
  | cons p l ih =>
    exact ((hf p.1).comp (continuous_apply _)).mul
      (ih.comp (continuous_pi fun _ => continuous_apply _))

end KS.RealTime.Arc
