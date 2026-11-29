import CertificatExtremites687
import DiviseurTemoin687
import InverseNatif687

namespace BorneExtremites687
theorem catalogue {x H : ℕ} (proof : TemoinIntervalle687.Window x H) :
    H ≤ Erdos687.Y x := by
  apply Transfert687.le_Y_of_covered
  obtain ⟨a, ha⟩ := DiviseurTemoin687.prime_cover proof
  refine ⟨fun _ => a, fun n hn => ?_⟩
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hn
  exact ha n lo hi

theorem at1321 : 5413 ≤ Erdos687.Y 1321 := catalogue CertificatExtremites687.At216.certificate
theorem at1583 : 5795 ≤ Erdos687.Y 1583 := catalogue CertificatExtremites687.At250.certificate

end BorneExtremites687
#print axioms BorneExtremites687.at1321
#print axioms BorneExtremites687.at1583
