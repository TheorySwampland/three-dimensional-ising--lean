module

public import UniqueCFT.Geometry.Wedge.Boost
public import UniqueCFT.Geometry.Wedge.Dual
public import UniqueCFT.Geometry.Wedge.Modular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cone generation of a local net

The wedge statements below are derived from open-set isotony and local
generation. The profile condition is a lower bound and the existence of
a positive parabolic majorant.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

abbrev Profile := ℝ → ℝ

structure Allowed (f : Profile) : Prop where
  lower : ∃ k : ℝ, ∀ x, k ≤ f x
  upper : ∃ r, IsParabola r ∧ f ≤ r

variable {f g : Profile} {a z d : ℝ}

theorem parabola_sum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y u v : ℝ) :
    parabola a x u + parabola b y v =
      parabola (a+b) ((a*x+b*y)/(a+b)) (u+v+a*b*(x-y)^2/(a+b)) := by
  have hp := add_pos ha hb
  funext t
  simp only [Pi.add_apply, parabola]
  field_simp
  ring

theorem IsParabola.add (hf : IsParabola f) (hg : IsParabola g) : IsParabola (f+g) := by
  obtain ⟨a, x, u, ha, rfl⟩ := hf
  obtain ⟨b, y, v, hb, rfl⟩ := hg
  exact ⟨_, _, _, add_pos ha hb, parabola_sum ha hb _ _ _ _⟩

theorem IsParabola.allowed (hf : IsParabola f) : Allowed f := by
  refine ⟨?_, ⟨_, hf, le_rfl⟩⟩
  obtain ⟨a, x, u, ha, rfl⟩ := hf
  exact ⟨u, fun t => le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))⟩

namespace Allowed

theorem bounded {k M : ℝ} (h : ∀ x, f x ∈ Set.Icc k M) : Allowed f :=
  ⟨⟨k, fun x => (h x).1⟩, ⟨_, ⟨_, 0, M, one_pos, rfl⟩,
    fun x => (h x).2.trans (le_add_of_nonneg_right (mul_nonneg zero_le_one (sq_nonneg _)))⟩⟩

theorem zero : Allowed 0 :=
  bounded (k := 0) (M := 0) (fun _ => ⟨le_rfl, le_rfl⟩)

theorem parabolic (ha : 0 < a) (z d : ℝ) : Allowed (parabola a z d) :=
  IsParabola.allowed ⟨a, z, d, ha, rfl⟩

theorem add (hf : Allowed f) (hg : Allowed g) : Allowed (f+g) := by
  obtain ⟨⟨k, hk⟩, ⟨r, hr, hfr⟩⟩ := hf
  obtain ⟨⟨l, hl⟩, ⟨s, hs, hgs⟩⟩ := hg
  exact ⟨⟨k+l, fun x => add_le_add (hk x) (hl x)⟩,
    ⟨_, hr.add hs, fun x => add_le_add (hfr x) (hgs x)⟩⟩

theorem scale (hf : Allowed f) (ha : 0 < a) : Allowed (a • f) := by
  obtain ⟨⟨k, hk⟩, ⟨_, ⟨b, x, u, hb, rfl⟩, hf⟩⟩ := hf
  refine ⟨⟨a*k, fun y => mul_le_mul_of_nonneg_left (hk y) ha.le⟩,
    ⟨_, ⟨_, x, a*u, mul_pos ha hb, rfl⟩, fun y => ?_⟩⟩
  simp only [Pi.smul_apply, smul_eq_mul, parabola, mul_assoc]
  simpa only [parabola, mul_add] using mul_le_mul_of_nonneg_left (hf y) ha.le

end Allowed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Local generation tests membership in the generated algebra using
open neighborhoods, with no lattice structure on the type of algebras. -/
structure Net (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  alg : Set Point → VonNeumannAlgebra H
  mono : Monotone alg
  generate : ∀ (S : Set Point) (A : VonNeumannAlgebra H), IsOpen S →
    (∀ p ∈ S, ∃ T : Set Point, IsOpen T ∧ p ∈ T ∧ alg T ≤ A) → alg S ≤ A

namespace Net

variable (N : Net H)

def cut (f : Profile) : VonNeumannAlgebra H := N.alg (region f)

theorem cut_anti : Antitone N.cut := fun _ _ h => N.mono (region_anti h)

theorem cut_le {A : VonNeumannAlgebra H}
    (h : ∀ r, IsParabola r → f ≤ r → N.cut r ≤ A) : N.cut f ≤ A := by
  apply N.generate _ _ (isOpen_region f)
  intro p hp
  obtain ⟨r, hr, hfr, hpr⟩ := exists_parabola hp
  exact ⟨_, isOpen_region r, hpr, h _ hr hfr⟩

theorem cut_shift_le {A : VonNeumannAlgebra H} (hf : Allowed f)
    (h : ∀ r, IsParabola r → f ≤ r → N.cut (r + quad a) ≤ A) :
    N.cut (f + quad a) ≤ A := by
  apply N.generate _ _ (isOpen_region _)
  intro p hp
  obtain ⟨_, hk⟩ := hf.lower
  obtain ⟨r, hr, hfr, hpr⟩ := exists_shifted_parabola hk hp
  exact ⟨_, isOpen_region _, hpr, h _ hr hfr⟩

theorem parabolic_transport {u : Motion H} (hf : Allowed f)
    (h : ∀ r, IsParabola r → conjugate u (N.cut r) = N.cut (r + quad a)) :
    conjugate u (N.cut f) = N.cut (f + quad a) := by
  apply le_antisymm
  · apply conjugate_le.mpr
    refine N.cut_le (fun r hr hfr => conjugate_le.mp ?_)
    rw [h r hr]
    exact N.cut_anti (fun y => add_le_add_left (hfr y) _)
  · apply N.cut_shift_le hf
    intro r hr hfr
    rw [← h r hr]
    exact conjugate_mono _ (N.cut_anti hfr)

end Net
end UniqueCFT.Geometry.Wedge
end
