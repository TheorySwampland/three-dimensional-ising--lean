module

public import UniqueCFT.Geometry.Pulse.StepContinuity
public import UniqueCFT.Entropy.WordPath
import Mathlib.Tactic.Ring

/-! The accumulated bend and drift of a finite path. Each pulse
contributes its own translated primitive; the primitive continues
affinely after that pulse. This convention keeps concatenation exact
and covers the two stationary shoulders without extra cases. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse PulseWord

def duration (h : ℝ) (w : Path) : ℝ := (Path.endpoint w).length * h

def span (h : ℝ) (i : Stroke) : ℝ := (Path.step i).length * h

def strength (k : ℝ) : Stroke → ℝ
  | .flat => 0
  | .pulse i => if i then k else -k

def pathBend (h τ k : ℝ) : Path → ℝ → ℝ
  | [], _ => 0
  | i :: w, a => strength k i * localRise h τ a + pathBend h τ k w (a - span h i)

def pathDrift (h τ k : ℝ) : Path → ℝ → ℝ
  | [], _ => 0
  | i :: w, a => strength k i * localArea h τ a + pathDrift h τ k w (a - span h i)

@[simp] theorem span_pulse (h : ℝ) (i : Bool) : span h (.pulse i) = h := by
  simp [span, Path.step]

@[simp] theorem span_flat (h : ℝ) : span h .flat = 4*h := by
  simp [span, Path.step, Path.horizontal]

@[simp] theorem duration_nil (h : ℝ) : duration h [] = 0 := by
  simp [duration, Path.endpoint, Path.horizontal]

theorem duration_cons (h : ℝ) (i : Stroke) (w : Path) :
    duration h (i :: w) = span h i + duration h w := by
  simp [duration, Path.endpoint, Path.join, span, add_mul]

theorem duration_append (h : ℝ) (w v : Path) :
    duration h (w ++ v) = duration h w + duration h v := by
  simp [duration, Path.endpoint_append, Path.join, add_mul]

theorem duration_nonneg {h : ℝ} (hh : 0 ≤ h) (w : Path) : 0 ≤ duration h w :=
  mul_nonneg (Nat.cast_nonneg _) hh

theorem pathBend_append (h τ k : ℝ) (w v : Path) (a : ℝ) :
    pathBend h τ k (w ++ v) a =
      pathBend h τ k w a + pathBend h τ k v (a - duration h w) := by
  induction w generalizing a with
  | nil => simp [pathBend]
  | cons i w ih =>
    rw [List.cons_append, pathBend, ih, duration_cons, sub_add_eq_sub_sub, pathBend, add_assoc]

theorem pathDrift_append (h τ k : ℝ) (w v : Path) (a : ℝ) :
    pathDrift h τ k (w ++ v) a =
      pathDrift h τ k w a + pathDrift h τ k v (a - duration h w) := by
  induction w generalizing a with
  | nil => simp [pathDrift]
  | cons i w ih =>
    rw [List.cons_append, pathDrift, ih, duration_cons, sub_add_eq_sub_sub, pathDrift, add_assoc]

@[fun_prop] theorem continuous_pathBend (h τ k : ℝ) (w : Path) :
    Continuous (pathBend h τ k w) := by
  induction w with
  | nil => exact continuous_const
  | cons i w ih =>
    simp only [pathBend, localRise]
    fun_prop

theorem hasDerivAt_pathDrift (h τ k : ℝ) (w : Path) (a : ℝ) :
    HasDerivAt (pathDrift h τ k w) (2 * pathBend h τ k w a) a := by
  induction w generalizing a with
  | nil =>
    simpa only [pathBend, mul_zero] using! hasDerivAt_const a (0 : ℝ)
  | cons i w ih =>
    have hd := ((hasDerivAt_localArea h τ a).const_mul (strength k i)).add
      ((ih _).comp a ((hasDerivAt_id' a).sub_const (span h i)))
    simp only [mul_one] at hd
    convert hd using 1
    · rfl
    · rw [pathBend]
      ring

@[fun_prop] theorem continuous_pathDrift (h τ k : ℝ) (w : Path) :
    Continuous (pathDrift h τ k w) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_pathDrift h τ k w x).continuousAt

end UniqueCFT.Entropy.Pulse
end
