module

public import StressTensor.Charge.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Algebra.ConstMulAction

/-! The support of the non-scalar part of the strain is a compact annulus.
All three relevant separations hold uniformly for small positive scales. -/

@[expose] public section
noncomputable section
namespace StressTensor.Charge

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {Δ : ℝ} {χ : ℝ → ℝ} {f F : Point 2 → ℝ}

theorem Window.shell_compact (w : Window Δ χ f F) : HasCompactSupport (shell χ) := by
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, a, b, v, H, ρ, _, _, hs, _, hH, _⟩ := (hpos.and w.tests).exists
  rw [show shell χ = H ∘ Homeomorph.smulOfNeZero t (ne_of_gt ht) from (funext hH).symm]
  exact hs.1.comp_homeomorph _

theorem Window.shell_ne (w : Window Δ χ f F) {u : Point 2} (hu : u ∈ tsupport (shell χ)) :
    u ≠ 0 := by
  rintro rfl
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_ : (0 : Point 2) ∉ tsupport (shell χ)) hu
  have hcont : Continuous (fun x : Point 2 => |radius x ^ 2|) := by unfold radius; fun_prop
  have hs : |radius 0 ^ 2| < 1 := by simp [radius]
  filter_upwards [(hcont.tendsto 0).eventually_lt_const hs] with x hx
  have he : χ =ᶠ[𝓝 (radius x ^ 2)] (fun _ => 1) :=
    ((continuous_abs.tendsto _).eventually_lt_const hx).mono fun r hr => w.inner _ hr.le
  simp only [shell, he.deriv_eq, deriv_const', mul_zero, zero_smul, Pi.zero_apply]

/-- A change of coordinates carries the closed support into the image of
the old support. Continuity of the probe itself is unnecessary. -/
theorem support_image {E : Type*} [Zero E] {L : Point 2 → Point 2} {a f : Point 2 → E}
    (hc : Continuous L) (hs : Function.Surjective L) (h : ∀ x, a (L x) = f x)
    (hf : HasCompactSupport f) :
    HasCompactSupport a ∧ tsupport a ⊆ L '' tsupport f := by
  have hi : IsCompact (L '' tsupport f) := hf.isCompact.image hc
  have hsub : tsupport a ⊆ L '' tsupport f := by
    refine closure_minimal ?_ hi.isClosed
    intro x hx
    obtain ⟨y, rfl⟩ := hs x
    exact ⟨y, subset_tsupport _ (by rw [Function.mem_support, ← h]; exact hx), rfl⟩
  exact ⟨hi.of_isClosed_subset (isClosed_tsupport _) hsub, hsub⟩

theorem dilated_support {E : Type*} [Zero E] {a f : Point 2 → E} {t : ℝ} (ht : 0 < t)
    (h : ∀ x, a (t • x) = f x) (hf : HasCompactSupport f) :
    HasCompactSupport a ∧ tsupport a ⊆ (fun x => t • x) '' tsupport f :=
  support_image (by fun_prop)
    (Homeomorph.smulOfNeZero t ht.ne').surjective h hf

theorem outer_support {a : Point 2 → ℝ} {t : ℝ} (ht : 0 < t)
    (h : ∀ x, a (e + t • x) = f x) (hf : HasCompactSupport f) :
    HasCompactSupport a ∧ tsupport a ⊆ (fun x => e + t • x) '' tsupport f :=
  support_image (by fun_prop)
    ((Homeomorph.smulOfNeZero t ht.ne').trans (Homeomorph.addLeft e)).surjective h hf

theorem e_ne : e ≠ 0 := by
  intro he
  have he' := congrFun he 0
  norm_num [e] at he'

theorem uniform_gap {X Y : Set (Point 2)} (hx : IsCompact X) (hy : IsCompact Y)
    (L R : ℝ → Point 2 → Point 2)
    (hL : Continuous (fun p : ℝ × Point 2 => L p.1 p.2))
    (hR : Continuous (fun p : ℝ × Point 2 => R p.1 p.2))
    (h : ∀ x ∈ X, ∀ y ∈ Y, L 0 x ≠ R 0 y) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ X, ∀ y ∈ Y, L t x ≠ R t y := by
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q ∈ X ×ˢ Y, L t q.1 ≠ R t q.2 := by
    refine (hx.prod hy).eventually_forall_of_forall_eventually fun q hq => ?_
    have l : Continuous (fun p : ℝ × Point 2 × Point 2 => L p.1 p.2.1) :=
      hL.comp (continuous_fst.prodMk continuous_snd.fst)
    have r : Continuous (fun p : ℝ × Point 2 × Point 2 => R p.1 p.2.2) :=
      hR.comp (continuous_fst.prodMk continuous_snd.snd)
    exact ((l.sub r).tendsto (0,q)).eventually_ne (sub_ne_zero.mpr
      (h q.1 hq.1 q.2 hq.2)) |>.mono fun _ hg => sub_ne_zero.mp hg
  exact (hb.filter_mono nhdsWithin_le_nhds).mono fun _ ht x h₁ y h₂ => ht (x, y) ⟨h₁, h₂⟩

/-- The three inequalities needed for the Ward and three-point integrals. -/
structure Separated (χ : ℝ → ℝ) (f F : Point 2 → ℝ) (t : ℝ) : Prop where
  near : ∀ u ∈ tsupport (shell χ), ∀ x ∈ tsupport f, t • u ≠ t ^ 2 • x
  far : ∀ u ∈ tsupport (shell χ), ∀ y ∈ tsupport f, t • u ≠ e + t ^ 2 • y
  pair : ∀ x ∈ tsupport f ∪ tsupport F, ∀ y ∈ tsupport f, t ^ 2 • x ≠ e + t ^ 2 • y

theorem Window.separated (w : Window Δ χ f F) : ∀ᶠ t in 𝓝[>] 0, Separated χ f F t := by
  have hn := uniform_gap w.shell_compact.isCompact w.compact.isCompact
    (fun _ u => u) (fun t x => t • x) (by fun_prop) (by fun_prop)
    (fun u hu _ _ => by simpa using w.shell_ne hu)
  have hf := uniform_gap w.shell_compact.isCompact w.compact.isCompact
    (fun t u => t • u) (fun t y => e + t ^ 2 • y) (by fun_prop) (by fun_prop)
    (fun _ _ _ _ => by simpa using Ne.symm e_ne)
  have hp := uniform_gap (w.compact.isCompact.union w.compactF.isCompact) w.compact.isCompact
    (fun t x => t ^ 2 • x) (fun t y => e + t ^ 2 • y) (by fun_prop) (by fun_prop)
    (fun _ _ _ _ => by simpa using Ne.symm e_ne)
  filter_upwards [self_mem_nhdsWithin, hn, hf, hp] with t ht ht₁ ht₂ ht₃
  refine ⟨fun u hu x hx => ?_, ht₂, ht₃⟩
  rw [sq, mul_smul]
  exact (smul_right_injective _ (ne_of_gt ht)).ne (ht₁ u hu x hx)

end StressTensor.Charge
end
