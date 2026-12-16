module

public import UniqueCFT.Model.Report.Null.Detect
public import UniqueCFT.Model.Report.Null.Vanish
public import UniqueCFT.Lattice.Report.Null.Decompose
public import UniqueCFT.Conformal.Radial.BoundedSeries

/-! The physical map from rapidly localized table readings to
magnetic sphere coordinates. Its kernel over all levels is precisely
the subspace defined by rapid exterior resampling decay. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (boundedSeries resolved sumSeries reading_spec negative_coordinate)
open scoped Classical

variable {A : Type} [Fintype A] {K : Kernel A} {R Δ : ℝ} {μ : FieldLaw}

def readLinear (μ : FieldLaw) (hL : Local K R) (a : A) (S : Finset Site) :
    ((Site → A) → ℝ) →ₗ[ℝ] Lp ℝ 2 μ.toMeasure where
  toFun := readField μ hL a S
  map_add' f g := by
    apply Lp.ext
    filter_upwards [readField_ae μ hL a S (f+g),readField_ae μ hL a S f,
      readField_ae μ hL a S g,Lp.coeFn_add (readField μ hL a S f) (readField μ hL a S g)]
      with X hx hf hg he
    rw [hx,he,Pi.add_apply,hf,hg]
    simp only [reading,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [readField_ae μ hL a S (c • f),readField_ae μ hL a S f,
      Lp.coeFn_smul c (readField μ hL a S f)] with X hx hf he
    rw [RingHom.id_apply,hx,he,Pi.smul_apply,hf]
    simp only [reading,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm c]

def layers (μ : FieldLaw) (hL : Local K R) (hr : R < 1/2) (a : A) :
    ↥(localized A) →ₗ[ℝ] boundedSeries μ :=
  (LinearMap.pi (fun j => (readLinear μ hL a (box j)).comp (slice a j))).codRestrict
    (boundedSeries μ) fun f => by
      obtain ⟨b,hs,hb⟩ := slice_bound a f
      exact ⟨fun j => readField_box μ hL hr a j (slice a j f),b,
        fun j => readField_bound μ hL a _ (hb j),hs⟩

theorem layers_apply (μ : FieldLaw) (hL : Local K R) (hr : R < 1/2) (a : A)
    (f : ↥(localized A)) (j : ℕ) :
    (layers μ hL hr a f).val j = readField μ hL a (box j) (slice a j f) := rfl

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)

def read (hL : Local K R) (hr : R < 1/2) (a : A) :
    ↥(localized A) →ₗ[ℝ] resolved hcf.1 :=
  (sumSeries hμ hcf).comp (layers μ hL hr a)

theorem read_apply (hL : Local K R) (hr : R < 1/2) (a : A) (f : ↥(localized A)) :
    (read hμ hcf hL hr a f).val = ∑' j, readField μ hL a (box j) (slice a j f) := rfl

variable {P : Protocol ν p} {i : P.menu.I} {n : ℕ} {hn : 0 < n} {J : Kernel P.menu.A}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {Q : Site → (Site → P.menu.A) → Law P.menu.A} {a : P.menu.A}

theorem coordinates_iff (h : Fixed P i μ n hn Δ J) (hL : Local J R) (hr : R < 1/2)
    (hl : Lawful (table μ hL) Q a) (f : ↥(localized P.menu.A)) :
    f.val ∈ invisible Q a ↔ ∀ e : ℝ,
      ((_root_.UniqueCFT.Radial.reading hcf.1 e).comp (read hμ hcf hL hr a)) f = 0 := by
  obtain ⟨b,hs,hb⟩ := slice_bound a f
  have eq : (fun x => ∑' j, slice a j f x) = f.val := funext fun x => (slice_sum a f x).tsum_eq
  constructor
  · intro hi e
    apply Subtype.ext
    have hv := reading_spec hcf.1 e (read hμ hcf hL hr a f)
    rcases lt_or_ge e 0 with he|he
    · exact hv.unique (negative_coordinate hμ hcf he _)
    have hh := invisible_remote h hL hl (fun j => slice_reads a j f) hb hs (eq.symm ▸ hi)
    exact decay_coordinate hμ hcf he hh hv
  intro he
  rw [←eq]
  refine invisible_of_coordinates hμ hcf hL hr hl (fun j => slice_reads a j f) hb hs ?_
  intro d _
  have hh := reading_spec hcf.1 d (read hμ hcf hL hr a f)
  have hd := he d
  rw [LinearMap.comp_apply] at hd
  rw [hd] at hh
  exact hh

end UniqueCFT.Report.Null
end
