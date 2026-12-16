module

public import UniqueCFT.Entropy.Repair.Join.Half
import Mathlib.Tactic.Linarith

/-! The eight directed half arcs. The direction determines which
endpoint is used as the angular origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join.Half

open Geometry Geometry.FourArc Geometry.RepairField Set

def Sized (h : Half) := ∀ a, Tiny a → h.length a ∈ Icc (2*a) (32*a)

private theorem bound {a : ℝ} {u v : Plane} (hu : NearTop a u) (hv : NearTop a v) :
    opening u v ≤ 32*a :=
  (abs_sub _ _).trans (by linarith only [hu.bound,hv.bound])

def arc₀ : Half :=
  ⟨true,p₀,n₀,n₁,1,.inr rfl,fun _ => by
    unfold p₀
    fun_prop⟩

theorem arc₀_size : Sized arc₀ := by
  intro a ha
  refine ⟨?_,bound ha.zero ha.first⟩
  change 2*a ≤ |angle (n₁ a) - angle (n₀ a)|
  exact le_trans (by linarith only [ha.one,ha.pos]) (le_abs_self _)

def back₀ : Half :=
  ⟨true,(fun R r a => arcEnd (p₀ R r a) (n₀ a) (n₁ a) r),n₁,n₀,-1,.inl rfl,fun _ => by
    unfold p₀ arcEnd
    fun_prop⟩

theorem back₀_size : Sized back₀ := by
  intro a ha
  refine ⟨?_,bound ha.first ha.zero⟩
  change 2*a ≤ |angle (n₀ a) - angle (n₁ a)|
  exact le_trans (by linarith only [ha.one,ha.pos]) (neg_le_abs _)

def arc₁ : Half :=
  ⟨false,p₁,n₁,n₂,1,.inr rfl,fun _ => by
    unfold p₁ p₀ arcEnd
    fun_prop⟩

theorem arc₁_size : Sized arc₁ := by
  intro a ha
  refine ⟨?_,bound ha.first ha.second⟩
  change 2*a ≤ |angle (n₂ a) - angle (n₁ a)|
  exact le_trans (by linarith only [ha.two,ha.pos]) (neg_le_abs _)

def back₁ : Half :=
  ⟨false,(fun R r a => arcEnd (p₁ R r a) (n₁ a) (n₂ a) (-R)),n₂,n₁,-1,.inl rfl,fun _ => by
    unfold p₁ p₀ arcEnd
    fun_prop⟩

theorem back₁_size : Sized back₁ := by
  intro a ha
  refine ⟨?_,bound ha.second ha.first⟩
  change 2*a ≤ |angle (n₁ a) - angle (n₂ a)|
  exact le_trans (by linarith only [ha.two,ha.pos]) (le_abs_self _)

def arc₂ : Half :=
  ⟨true,p₂,n₂,n₃,1,.inr rfl,fun _ => by
    unfold p₂ p₁ p₀ arcEnd
    fun_prop⟩

theorem arc₂_size : Sized arc₂ := by
  intro a ha
  refine ⟨?_,bound ha.second ha.third⟩
  change 2*a ≤ |angle (n₃ a) - angle (n₂ a)|
  exact le_trans (by linarith only [ha.three,ha.pos]) (le_abs_self _)

def back₂ : Half :=
  ⟨true,(fun R r a => arcEnd (p₂ R r a) (n₂ a) (n₃ a) r),n₃,n₂,-1,.inl rfl,fun _ => by
    unfold p₂ p₁ p₀ arcEnd
    fun_prop⟩

theorem back₂_size : Sized back₂ := by
  intro a ha
  refine ⟨?_,bound ha.third ha.second⟩
  change 2*a ≤ |angle (n₂ a) - angle (n₃ a)|
  exact le_trans (by linarith only [ha.three,ha.pos]) (neg_le_abs _)

def arc₃ : Half :=
  ⟨false,p₃,n₃,n₄,1,.inr rfl,fun _ => by
    unfold p₃ p₂ p₁ p₀ arcEnd
    fun_prop⟩

theorem arc₃_size : Sized arc₃ := by
  intro a ha
  refine ⟨?_,bound ha.third ha.last⟩
  change 2*a ≤ |angle (n₄ a) - angle (n₃ a)|
  exact le_trans (by linarith only [ha.four,ha.pos]) (neg_le_abs _)

def back₃ : Half :=
  ⟨false,(fun R r a => arcEnd (p₃ R r a) (n₃ a) (n₄ a) (-R)),n₄,n₃,-1,.inl rfl,fun _ => by
    unfold p₃ p₂ p₁ p₀ arcEnd
    fun_prop⟩

theorem back₃_size : Sized back₃ := by
  intro a ha
  refine ⟨?_,bound ha.last ha.third⟩
  change 2*a ≤ |angle (n₃ a) - angle (n₄ a)|
  exact le_trans (by linarith only [ha.four,ha.pos]) (le_abs_self _)

end UniqueCFT.Entropy.Repair.Join.Half
end
