module

public import UniqueCFT.Geometry.Wedge.Cocycle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# One strong limit and a fixed modular ratio determine a fourth corner

The matrix approximants may depend on the vector and on the geometry.
No convergence of the two factors of the ratio is assumed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def StrongLimit {ι : Type*} (U : ι → Motion H) (l : Filter ι) (A : Motion H) : Prop :=
  ∀ x, Tendsto (fun i => U i x) l (𝓝 (A x))

namespace StrongLimit

variable {ι : Type*} {U V : ι → Motion H} {l : Filter ι} {A B : Motion H}

theorem mul (hu : StrongLimit U l A) (hv : StrongLimit V l B) :
    StrongLimit (fun i => U i * V i) l (A * B) := by
  intro x
  have he := (tendsto_iff_dist_tendsto_zero.mp (hv x)).add
    (tendsto_iff_dist_tendsto_zero.mp (hu (B x)))
  rw [zero_add] at he
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) he
  have hd := dist_triangle (U i (V i x)) (U i (B x)) (A (B x))
  rw [(U i).isometry.dist_eq] at hd
  exact hd

theorem unique [l.NeBot] (hu : StrongLimit U l A) (hv : StrongLimit U l B) : A = B := by
  ext x
  exact tendsto_nhds_unique (hu x) (hv x)

end StrongLimit

namespace Corner

def Vanishing (η : ℕ → ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∃ᶠ m in atTop, η j m < δ

/-- D and E are vacuum orbits of two fixed cyclic algebras, an interior
one and an exterior one. T is the ratio of the two left-hand motions. -/
def Paired (Ω : H) (D E : Set H) (Y C : ℕ → Motion H) (T : Motion H)
    (η : ℕ → ℕ → ℝ) : Prop :=
  ∀ x ∈ D, ∀ z ∈ D, ∀ e ∈ E, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in atTop,
    Comparison Ω (Y j x) (C j z) e (dist (T x) z) K (η j)

variable {Ω : H} {D E : Set H} {Y C : ℕ → Motion H} {T A : Motion H}
    {η : ℕ → ℕ → ℝ}

theorem Paired.strong (h : Paired Ω D E Y C T η) (hd : Dense D) (he : Dense E)
    (hc : StrongLimit C atTop A) (hv : Vanishing η) :
    StrongLimit Y atTop (A * T) := by
  intro ξ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := ε / 16
  have hpos : 0 < d := by unfold d; positivity
  obtain ⟨x, hx, h₁⟩ := Metric.mem_closure_iff.mp (hd ξ) d hpos
  obtain ⟨z, hz, h₂⟩ := Metric.mem_closure_iff.mp (hd (T ξ)) d hpos
  obtain ⟨e, hE, h₃⟩ := Metric.mem_closure_iff.mp (he (A z)) d hpos
  obtain ⟨K, hK, htest⟩ := h x hx z hz e hE
  have hp : 0 < K+1 := by positivity
  have hδ : 0 < d/(K+1) := div_pos hpos hp
  have hk : K * (d/(K+1)) < d := by field_simp; linarith only [hpos]
  filter_upwards [htest, hv _ hδ, Metric.tendsto_nhds.mp (hc z) d hpos] with j hj hm ha
  have hb := hj.le hK hm
  have ht := dist_triangle (Y j ξ) (Y j x) (A (T ξ))
  have hu := dist_triangle (Y j x) (C j z) (A (T ξ))
  have hw := dist_triangle (C j z) (A z) (A (T ξ))
  have hxz := dist_triangle (T x) (T ξ) z
  rw [(Y j).isometry.dist_eq] at ht
  rw [A.isometry.dist_eq, dist_comm z] at hw
  rw [T.isometry.dist_eq, dist_comm x] at hxz
  change dist (Y j ξ) (A (T ξ)) < ε
  have he' := dist_triangle (C j z) (A z) e
  unfold d at *
  linarith only [ht, hu, hw, hxz, he', h₁, h₂, h₃, ha, hb, hk, hε]

end Corner
end UniqueCFT.Geometry.Wedge
end
