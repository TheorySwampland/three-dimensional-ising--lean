module

public import UniqueCFT.Geometry.Wedge.Additivity

/-! Strong limits of conjugations by unitaries approaching the identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} {l : Filter ι} {u v : ι → Motion H}

def ToIdentity (u : ι → Motion H) (l : Filter ι) : Prop :=
  ∀ ξ : H, Tendsto (fun i => u i ξ) l (𝓝 ξ)

theorem ToIdentity.apply {z : ι → H} {ξ : H} (hu : ToIdentity u l)
    (hz : Tendsto z l (𝓝 ξ)) : Tendsto (fun i => u i (z i)) l (𝓝 ξ) := by
  have he := (tendsto_iff_dist_tendsto_zero.mp hz).add
    (tendsto_iff_dist_tendsto_zero.mp (hu ξ))
  rw [zero_add] at he
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) he
  have hd := dist_triangle (u i (z i)) (u i ξ) ξ
  rw [(u i).isometry.dist_eq] at hd
  exact hd

theorem ToIdentity.mul (hu : ToIdentity u l) (hv : ToIdentity v l) :
    ToIdentity (fun i => u i * v i) l :=
  fun ξ => hu.apply (hv ξ)

theorem ToIdentity.inv (hu : ToIdentity u l) : ToIdentity (fun i => (u i)⁻¹) l := by
  intro ξ
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine (tendsto_iff_dist_tendsto_zero.mp (hu ξ)).congr' (Eventually.of_forall fun i => ?_)
  change dist (u i ξ) ξ = dist ((u i).symm ξ) ξ
  conv_rhs => rw [← (u i).isometry.dist_eq, LinearIsometryEquiv.apply_symm_apply]
  exact dist_comm _ _

variable [CompleteSpace H]

theorem ToIdentity.closed [l.NeBot] (hu : ToIdentity u l) {M N : VonNeumannAlgebra H}
    (h : ∀ᶠ i in l, conjugate (u i) M ≤ N) : M ≤ N := by
  intro A hA
  refine mem_of_strong (l := l) (A := fun i => (u i).conjStarAlgEquiv A) ?_ ?_
  · filter_upwards [h] with i hi
    apply hi
    rw [mem_conjugate, StarAlgEquiv.symm_apply_apply]
    exact hA
  · intro ξ
    exact hu.apply ((A.continuous.tendsto _).comp (hu.inv ξ))

namespace System

variable (S : System H)

/-- Only the ordinary vertical translation and a single cone flow are
tested for continuity here. -/
structure Strong (S : System H) : Prop where
  vertical : ToIdentity S.weyl.vertical (𝓝 0)
  cone : ToIdentity S.cone (𝓝 0)

theorem Strong.padding {S : System H} (hs : S.Strong) {d : ι → ℝ}
    (hd : Tendsto d l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < d i) :
    ToIdentity (fun i => S.flow (parabola (d i) 0 (d i)) 1) l := by
  have hv : ToIdentity (fun i => S.weyl.vertical (d i)) l :=
    fun ξ => (hs.vertical ξ).comp hd
  have hq : ToIdentity (fun i => S.cone (d i)) l := fun ξ => (hs.cone ξ).comp hd
  intro ξ
  refine (hv.mul hq ξ).congr' ?_
  filter_upwards [hp] with i hi
  simp only [S.shifted_flow hi, mul_one, Weyl.zero, one_mul, inv_one]

end System
end UniqueCFT.Geometry.Wedge
end
