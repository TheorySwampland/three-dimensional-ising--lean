module

public import UniqueCFT.Lattice.Report.Arc.Far.UniformRemainder
public import UniqueCFT.Lattice.Report.Arc.Far.Spectrum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A moving insertion can be tested against an arbitrary framed
exterior after subtracting finitely many channels. The polynomial
growth exponent is fixed before the required order. Enlarging the
finite family of channels only changes the controlling seminorm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Separation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped TensorProduct Classical

variable {ι : Type*} {B Y H : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup H] [Module ℝ H] {L : Local B Y →ₗ[B] Mark B H}

def movingRead (L : Local B Y →ₗ[B] Mark B H) (l : Mark B H →ₗ[ℝ] ℝ)
    (J : Local B Y) (u : Site) : Local B Y →ₗ[ℝ] ℝ :=
  l ∘ₗ L.restrictScalars ℝ ∘ₗ (prod B Y J).restrictScalars ℝ ∘ₗ
    (shiftA B Y u).restrictScalars ℝ

theorem movingRead_continuous (hL : let _ := localTopology Y; ScalarRead L)
    (l : Mark B H →ₗ[ℝ] ℝ) (J : Local B Y) (u : Site) (c : B) :
    let _ := localTopology Y
    Continuous (fun f : ↥(localized Y) => movingRead L l J u (c ⊗ₜ[ℝ] f)) := by
  intro _
  obtain ⟨p,C,hC,hh⟩ := read_control hL l
  let M := ∑ i, ‖(Module.finBasis ℝ B).coord i c‖
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hj := total_nonneg p J
  let F := movingRead L l J u ∘ₗ TensorProduct.mk ℝ B ↥(localized Y) c
  refine WithSeminorms.continuous_real_rng (local_withSeminorms Y) F
    ⟨{p},⟨C*total p J*(2*(1+(latticeRadius u:ℝ))^p)*M,by positivity⟩,fun f => ?_⟩
  rw [Finset.sup_singleton]
  change l (L (prod B Y J (shiftA B Y u (c ⊗ₜ[ℝ] f)))) ≤
    C*total p J*(2*(1+(latticeRadius u:ℝ))^p)*M*gauge p f
  refine ((le_abs_self _).trans (hh _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (total_shift _ _ _) (mul_nonneg hC hj)).trans_eq ?_
  have hu : total p (c ⊗ₜ[ℝ] f) = M * gauge p f := by
    simp only [total,M,coefficient_tmul,map_smul_eq_mul,Finset.sum_mul]
  rw [hu]
  ring

variable [Fintype Y] {b : Null.Base B} {w : Radial.Weight} {a : Y}
    {q : B ⊗[ℝ] Radial.Space Y} {s : Scale ι} {k : ι → ℕ} {u : ι → Site}
    {J : ι → Local B Y}
    {E : ℝ → Type} [∀ e, AddCommGroup (E e)] [∀ e, Module ℝ (E e)]
    {U : ∀ e, Local B Y →ₗ[B] Mark B (E e)}
    {M : ∀ e, Mark B (E e) →ₗ[B] Local B Y}

theorem Framed.uniform (h : Framed s u k J)
    (hu : Short s (fun i => latticeRadius (u i))) (hk : near s k)
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ Resampling.extended b w a q, L F = 0)
    (hq : Resampling.RegularEnergy w a q) (l : Mark B H →ₗ[ℝ] ℝ)
    (hs : Spectrum (E := fun e => Mark B (E e)) b w a q U M)
    (hU : let _ := localTopology Y; ∀ e, ScalarRead (U e)) :
    ∃ Q : ℕ, ∀ N : ℕ, ∃ D : Finset ℝ, ∀ S : Finset ℝ, D ⊆ S →
      ∃ t : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ V : Local B Y, ∀ i,
        s.gap i ^ N * |l (L (Arc.prod B Y (J i)
          (shiftA B Y (u i) (V - ∑ e ∈ S, M e (U e V)))))| ≤ C * s.extent i ^ Q * total t V := by
  obtain ⟨p,Q,hp⟩ := h.remainder hu hk hL hz hq l
  refine ⟨Q,fun N => ?_⟩
  obtain ⟨D,hD⟩ := hs.finite N p
  refine ⟨D,fun S hS => ?_⟩
  let G i := movingRead L l (J i) (u i)
  let F i := remainderRead U M S (G i)
  have he (i V) : F i V =
      l (L (Arc.prod B Y (J i) (shiftA B Y (u i) (V - ∑ e ∈ S, M e (U e V))))) := by
    rw [show F i = remainderRead U M S (G i) from rfl,remainderRead_apply,←map_sum,←map_sub]
    rfl
  have hc : let _ := localTopology Y
      ∀ i c, Continuous (fun f : ↥(localized Y) => F i (c ⊗ₜ[ℝ] f)) := by
    intro _ i c
    simp only [F,remainderRead_apply]
    exact (movingRead_continuous hL l (J i) (u i) c).sub (continuous_finsetSum _ fun e _ =>
      hU e c (G i ∘ₗ (M e).restrictScalars ℝ))
  have hb (V) : ∃ C : ℝ, ∀ i, s.gap i ^ N * |F i V| ≤ C * s.extent i ^ Q := by
    have hr := expand_remaining (S := S) (D := D) hs.section_eq hs.orthogonal V
      (fun _ hx hn => (hn (hS hx)).elim)
    obtain ⟨C,_,hC⟩ := hp N _ (hD _ hr)
    exact ⟨C,fun i => by rw [he]; exact hC i⟩
  obtain ⟨t,C,hC,hh⟩ := scaled_read F (fun i => s.extent i ^ Q) (fun i => s.gap i ^ N)
    (fun i => pow_pos (s.extent_pos i) Q) (fun i => (pow_pos (s.gap_pos i) N).le) hc hb
  exact ⟨t,C,hC,fun V i => by rw [←he]; exact hh V i⟩

end UniqueCFT.Report.Arc.Far
end
