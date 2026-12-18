module

public import StressTensor.Affine.Locality.Radius
import Mathlib.Tactic.Linarith

/-! A rectangle of four settings. In one direction only sites near
the center y change. In the other, all changes are far from y.
The second pair is allowed to be supported on a smaller domain. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open MeasureTheory QFTModel.Ising3D UniqueCFT.Observation UniqueCFT.Overlap
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open IsingI.Harnack (radius_triangle radius_symm)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : CriticalState} {D E : Finset Site} {a b c f : Setting D}
    {s k : ℕ} {α d l H N C L W X : ℝ} {o y : Site} {u : Velocity}
    {R : Action ν D μ s α d l H N C}

def Remote (a b : Setting D) (y : Site) (s : ℕ) (X : ℝ) : Prop :=
  ∀ i : ↥D, (latticeRadius (i.val-y):ℝ) + 3*s < X →
    a.b i.val = b.b i.val ∧ (i ∈ a.mask ↔ i ∈ b.mask)

def Reach (b : Setting D) (y : Site) (W : ℝ) : Prop :=
  ∀ i ∈ D, b.b i ≠ 0 → (latticeRadius (i-y):ℝ) ≤ 16*W

structure Layout (R : Action ν D μ s α d l H N C) (a b c f : Setting D)
    (y : Site) (L W X : ℝ) : Prop where
  big : Window D y L
  small : (s:ℝ) ≤ W
  nested : W ≤ L
  pos : 0 ≤ X
  distance : X ≤ 16*W
  ha : Valid ν s α d a
  hb : Allowed ν s d b
  hc : Valid ν s α d c
  hf : Allowed ν s d f
  core : ∀ i ∈ D, (latticeRadius (i-y):ℝ) ≤ W → α ≤ varianceScale ν s * b.b i ^ 2
  rb : Reach b y W
  rf : Reach f y W
  ab : Remote a b y s X
  cf : Remote c f y s X
  ac : Change a c y s
  bf : Change b f y s
  left : R.link a b
  right : R.link c f
  top : R.link a c
  bottom : R.link b f

theorem Valid.allowed (h : Valid ν s α d a) : Allowed ν s d a := ⟨h.upper, h.nonneg⟩

theorem Valid.full (h : Valid ν s α d a) (hd : Window D y L) (hk : 8 * (k:ℝ) ≤ L) :
    Full ν s α D a.b y k := by
  intro i hi
  have ht := hd.inside i ((show (latticeRadius (i-y):ℝ) ≤ 8*k by exact_mod_cast hi).trans hk)
  exact ⟨ht, h.lower i ht⟩

theorem Reach.vanish (h : Reach b y W) (hl : l ≤ 1)
    (hfar : 16*W + s < (latticeRadius (o-y):ℝ)) (hu : Small o s l H u) :
    R.run b u = 0 := by
  apply R.zero_off
  intro i hi hb
  have hr := radius_triangle o i y
  rw [radius_symm o i] at hr
  have hr' : (latticeRadius (o-y):ℝ) ≤ (latticeRadius (i-o):ℝ) + latticeRadius (i-y) := by
    exact_mod_cast hr
  apply hu.zero
  have hle := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) s) hl
  linarith only [h i hi hb, hr', hfar, hle, Nat.cast_nonneg (α := ℝ) s]

theorem Change.match_center (h : Change a c y s) :
    Match a c (D.filter (fun i => latticeRadius (i-y) ≤ 3*s)) :=
  fun i hi => h i (lt_of_not_ge (fun hle => hi (Finset.mem_filter.mpr ⟨i.property, hle⟩)))

theorem Remote.match_away (h : Remote a b y s X) :
    Match a b (D.filter (fun i => X ≤ (latticeRadius (i-y):ℝ) + 3*s)) :=
  fun i hi => h i (lt_of_not_ge (fun hle => hi (Finset.mem_filter.mpr ⟨i.property, hle⟩)))

namespace Layout

variable (h : Layout R a b c f y L W X)
include h

theorem near (hk : k = step o y X) (hlarge : 2*s ≤ k)
    (hsize : 128 * (k:ℝ) ≤ L) (ho : latticeRadius (o-y) ≤ 16*k) (hu : Small o s l H u) :
    L2Bound μ (R.rectangle a b c f u) (2 * (C * (((16*k:ℕ):ℝ)/s)^(-N))) := by
  have hx := step_near hk ho h.pos
  have hk' : 8 * ((16*k:ℕ):ℝ) ≤ L := by push_cast; linarith
  have ht : Band o y (16*k) (D.filter (fun i => X ≤ (latticeRadius (i-y):ℝ) + 3*s)) := by
    refine Or.inl ⟨ho, ?_⟩
    intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    have hs' : 2*(s:ℝ) ≤ k := by exact_mod_cast hlarge
    have hle : (8:ℝ)*(16*k) ≤ latticeRadius (i-y) := by linarith
    exact_mod_cast hle
  rw [Action.rectangle_apply, two_mul]
  exact (R.paired c f h.hc.allowed h.hf h.right _ _ _ _ (by omega)
    h.cf.match_away ht (h.hc.full h.big hk') u hu).sub
    (R.paired a b h.ha.allowed h.hb h.left _ _ _ _ (by omega)
      h.ab.match_away ht (h.ha.full h.big hk') u hu)

theorem far (hk : k = step o y X) (hlarge : 2*s ≤ k)
    (hsize : 128 * (k:ℝ) ≤ L) (ho : 16*k < latticeRadius (o-y))
    (hl : l ≤ 1) (hC : 0 ≤ C) (hu : Small o s l H u) :
    L2Bound μ (R.rectangle a b c f u) (2 * (C * ((k:ℝ)/s)^(-N))) := by
  have ht : Band o y k (D.filter (fun i => latticeRadius (i-y) ≤ 3*s)) :=
    Or.inr ⟨by omega, fun i hi => le_trans (Finset.mem_filter.mp hi).2 (by omega)⟩
  have hfull := h.ha.full h.big (k := k) (by linarith)
  rw [Action.rectangle_swap, Action.rectangle_apply, two_mul]
  refine L2Bound.sub ?_ (R.paired a c h.ha.allowed h.hc.allowed h.top _ _ _ _
    hlarge h.ac.match_center ht hfull u hu)
  rcases le_or_gt (8*(k:ℝ)) W with hW | hW
  · have hb : Full ν s α D b.b y k := by
      intro i hi
      have hD := (hfull i hi).1
      exact ⟨hD, h.core i hD ((show (latticeRadius (i-y):ℝ) ≤ 8*k by exact_mod_cast hi).trans hW)⟩
    exact R.paired b f h.hb h.hf h.bottom _ _ _ _ hlarge h.bf.match_center ht hb u hu
  have hx := step_far hk h.pos hW h.distance h.small
  rw [h.rf.vanish (R := R) hl hx hu, h.rb.vanish (R := R) hl hx hu, sub_zero]
  exact (L2Bound.zero μ).mono (by positivity)

end Layout

end StressTensor.Affine.Locality
end
