import OHFinite
namespace OddOdd
open OddHeight.Strip
set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

def single (k : ℕ) : Rule := ⟨1,0,1,0,k,0⟩

theorem baseK3_9 : Ready (single 3) 9 3 181 (unpack (single 3) 766400395958803750538399) :=
  certified (single 3) 9 3 181 766400395958803750538399 (by decide +kernel)

theorem baseK3_11 : Ready (single 3) 11 3 181 (unpack (single 3) 183469275067029395158832832551) :=
  certified (single 3) 11 3 181 183469275067029395158832832551 (by decide +kernel)

theorem baseK3_13 : Ready (single 3) 13 3 181 (unpack (single 3) 58471032691098939187630376560682001) :=
  certified (single 3) 13 3 181 58471032691098939187630376560682001 (by decide +kernel)

theorem familyK3 {n : ℕ} (odd : n%2=1) (size : 9≤n) : Has (single 3) n := by
  by_cases e9 : n=9+6*((n-9)/6)
  · exact extend baseK3_9 n e9
  by_cases e11 : n=11+6*((n-11)/6)
  · exact extend baseK3_11 n e11
  exact extend baseK3_13 n (by omega)

theorem baseK4_19 : Ready (single 4) 19 4 181 (unpack (single 4) 725145106220242853917688468091131909466253934725183) :=
  certified (single 4) 19 4 181 725145106220242853917688468091131909466253934725183 (by decide +kernel)

theorem baseK4_21 : Ready (single 4) 21 4 181 (unpack (single 4) 164292194026050996431835722089052178827155293888601732614) :=
  certified (single 4) 21 4 181 164292194026050996431835722089052178827155293888601732614 (by decide +kernel)

theorem baseK4_23 : Ready (single 4) 23 4 181 (unpack (single 4) 60363168244948033029114706595850248320118426403410726543175801) :=
  certified (single 4) 23 4 181 60363168244948033029114706595850248320118426403410726543175801 (by decide +kernel)

theorem baseK4_25 : Ready (single 4) 25 4 181 (unpack (single 4) 17389306616769512643774001180311470126452120000348237920531239445126) :=
  certified (single 4) 25 4 181 17389306616769512643774001180311470126452120000348237920531239445126 (by decide +kernel)

theorem familyK4 {n : ℕ} (odd : n%2=1) (size : 19≤n) : Has (single 4) n := by
  by_cases e19 : n=19+8*((n-19)/8)
  · exact extend baseK4_19 n e19
  by_cases e21 : n=21+8*((n-21)/8)
  · exact extend baseK4_21 n e21
  by_cases e23 : n=23+8*((n-23)/8)
  · exact extend baseK4_23 n e23
  exact extend baseK4_25 n (by omega)

theorem baseK5_15 : Ready (single 5) 15 5 181 (unpack (single 5) 13375390802496129044423549299514395416228) :=
  certified (single 5) 15 5 181 13375390802496129044423549299514395416228 (by decide +kernel)

theorem baseK5_17 : Ready (single 5) 17 5 181 (unpack (single 5) 603001202807323343406602704619724455884658208) :=
  certified (single 5) 17 5 181 603001202807323343406602704619724455884658208 (by decide +kernel)

theorem baseK5_19 : Ready (single 5) 19 5 181 (unpack (single 5) 726813758044993561539144398091605443185147021944895) :=
  certified (single 5) 19 5 181 726813758044993561539144398091605443185147021944895 (by decide +kernel)

theorem baseK5_21 : Ready (single 5) 21 5 181 (unpack (single 5) 164085168972338826678564214953084594518254249215436333574) :=
  certified (single 5) 21 5 181 164085168972338826678564214953084594518254249215436333574 (by decide +kernel)

theorem baseK5_23 : Ready (single 5) 23 5 181 (unpack (single 5) 60302001782866052880869976568205830246899463514073028070505593) :=
  certified (single 5) 23 5 181 60302001782866052880869976568205830246899463514073028070505593 (by decide +kernel)

theorem familyK5 {n : ℕ} (odd : n%2=1) (size : 15≤n) : Has (single 5) n := by
  by_cases e15 : n=15+10*((n-15)/10)
  · exact extend baseK5_15 n e15
  by_cases e17 : n=17+10*((n-17)/10)
  · exact extend baseK5_17 n e17
  by_cases e19 : n=19+10*((n-19)/10)
  · exact extend baseK5_19 n e19
  by_cases e21 : n=21+10*((n-21)/10)
  · exact extend baseK5_21 n e21
  exact extend baseK5_23 n (by omega)

theorem baseB23_11 : Ready B23 11 3 181 (unpack B23 54764557328389059201439445543) :=
  certified B23 11 3 181 54764557328389059201439445543 (by decide +kernel)

theorem baseB23_13 : Ready B23 13 3 181 (unpack B23 14287746877353392390317955910205969) :=
  certified B23 13 3 181 14287746877353392390317955910205969 (by decide +kernel)

theorem baseB23_15 : Ready B23 15 3 181 (unpack B23 4533847163008682152685568247531892716708) :=
  certified B23 15 3 181 4533847163008682152685568247531892716708 (by decide +kernel)

theorem familyB23 {n : ℕ} (odd : n%2=1) (size : 11≤n) : Has B23 n := by
  by_cases e11 : n=11+6*((n-11)/6)
  · exact extend baseB23_11 n e11
  by_cases e13 : n=13+6*((n-13)/6)
  · exact extend baseB23_13 n e13
  exact extend baseB23_15 n (by omega)

end OddOdd
#print axioms OddOdd.familyK3
#print axioms OddOdd.familyK4
#print axioms OddOdd.familyK5
#print axioms OddOdd.familyB23
