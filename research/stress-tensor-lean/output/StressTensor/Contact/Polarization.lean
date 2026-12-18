module

public import StressTensor.Contact.Slot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a translated packet the two channel bounds suffice even for
a test matrix which varies with the lattice center. A coordinate
permutation rotates the packet, preserving all its constants. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory QFTModel.Ising3D UniqueCFT.Mixing
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Spatial (Cube)
open StressTensor.Unit (Cell Channel permute)
open StressTensor.Agreement (FiniteSpin)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {m n t : ℕ} {M a Z : ℝ} {w : Fin m → Site → ℝ}
    {P : Tensor → Cell} {A : Tensor} {p : Filter ℝ} {u v : Cutoff}

abbrev Score := Tensor → ℝ → Observable

def cells (P : Tensor → Cell) : Score := fun A => (P A).value

def templates (ℓ : ℝ × ℝ) : Score := fun A _ => source ℓ A

structure LinearScore (F : Score) : Prop where
  finite : ∀ A S, FiniteSpin (F A S)
  add : ∀ A B S, F (A+B) S = F A S + F B S
  smul : ∀ (c : ℝ) A S, F (c • A) S = c • F A S
  perm : ∀ (b : Cube), (∀ i, b.reverse i = false) → ∀ A S σ,
    F (permute b A) S σ = F A S (σ ∘ b.site)

theorem cell_score (h : Cell.Covariant P) : LinearScore (cells P) :=
  ⟨fun A S => ⟨_,(P A).support S⟩,h.add,h.smul,fun b hb A S σ => (h.perm b hb A S σ).symm⟩

theorem template_score (ℓ : ℝ × ℝ) : LinearScore (templates ℓ) where
  finite A _ := ⟨_,source_local ℓ A⟩
  add A B S := by
    funext σ
    simp only [templates,source,contract,Matrix.add_apply,mul_add,Finset.sum_add_distrib,
      Pi.add_apply]
  smul c A S := by
    funext σ
    simp only [templates,source,contract_comm (latticeTensor _ _ _),contract_smul_left,
      Pi.smul_apply,smul_eq_mul]
  perm b hb A _ σ := (Unit.contract_permute ℓ b hb σ A).symm

def rotatePacket (b : Cube) (w : Fin m → Site → ℝ) (i : Fin m) (x : Site) :=
  w i (b.site x)

theorem Packet.rotate (hw : Packet w a Z M) (b : Cube) :
    Packet (rotatePacket b w) a Z M := by
  refine ⟨hw.mesh,hw.unit,hw.constant,fun i x => hw.bound i (b.site x),?_⟩
  intro i x
  simpa only [rotatePacket,site_zero,cube_radius] using hw.diff i (b.site x)

theorem rotated_leg (b : Cube) (w : Fin m → Site → ℝ) (i : Fin m)
    (s n : ℕ) (σ : SpinConfiguration) :
    leg (rotatePacket b w i) s n (σ ∘ b.site) = leg (w i) s n σ := by
  unfold leg reading
  refine Finset.sum_equiv b.site (fun x => ?_) (fun _ _ => rfl)
  simp only [mem_band,cube_radius]

variable {F G : Score}

theorem LinearScore.rotate (h : LinearScore F) (b : Cube) (hb : ∀ i, b.reverse i = false)
    (ν : CriticalState) (A : Tensor) (S : ℝ) (w : Fin m → Site → ℝ) (n s : ℕ) :
    readingCut ν (F (permute b A) S) w n s =
      readingCut ν (F A S) (rotatePacket b w) n s := by
  obtain ⟨T,hT⟩ := h.finite A S
  have hg : SpinLocal (band s n) (fun σ => ∏ i, leg (rotatePacket b w i) s n σ) :=
    local_product fun _ _ => leg_local _ _ _
  rw [readingCut,readingCut,← b.spin ν (hT.product hg)]
  apply integral_congr_ae
  refine Eventually.of_forall fun σ => ?_
  change _ = F A S (σ ∘ b.site) * (∏ i, leg (rotatePacket b w i) s n (σ ∘ b.site))
  simp only [h.perm b hb,rotated_leg]

theorem Small.rotate (hs : Small ν z (F A) (G A) u v p) (hf : LinearScore F)
    (hg : LinearScore G) (b : Cube) (hb : ∀ i, b.reverse i = false) :
    Small ν z (F (permute b A)) (G (permute b A)) u v p := by
  intro m L M hL hM ε hε
  filter_upwards [hs m hL hM ε hε] with ρ hρ
  filter_upwards [hρ] with a ha n hn hn' w hw
  rw [hf.rotate b hb,hg.rotate b hb]
  exact ha n hn hn' _ (hw.rotate b)

def LinearScore.reading_linear (h : LinearScore F)
    (ν : CriticalState) (S : ℝ) (w : Fin m → Site → ℝ) (n s : ℕ) :
    Tensor →ₗ[ℝ] ℝ := by
  have hp : FiniteSpin (fun σ => ∏ i, leg (w i) s n σ) :=
    ⟨band s n,local_product fun _ _ => leg_local _ _ _⟩
  refine ⟨⟨fun A => readingCut ν (F A S) w n s,?_⟩,?_⟩
  · intro A B
    simp only [readingCut,h.add,Pi.add_apply,add_mul]
    exact integral_add (((h.finite A S).mul hp).integrable ν) (((h.finite B S).mul hp).integrable ν)
  intro d A
  simp only [readingCut,h.smul,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,RingHom.id_apply]

end StressTensor.Contact
end
