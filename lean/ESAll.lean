import EF0
import EF1
import EF2
import EF3
import EF4
import EF5
import EF6
import EF7
import EF8

namespace EvenSlope

set_option maxHeartbeats 8000000 in
theorem all_cases (v : ℕ) (lo : 1 ≤ v) (hi : v ≤ 85) : Cases (6*v) := by
  by_cases b43 : v ≤ 43
  · by_cases b22 : v ≤ 22
    · by_cases b11 : v ≤ 11
      · by_cases b6 : v ≤ 6
        · by_cases b3 : v ≤ 3
          · by_cases b2 : v ≤ 2
            · by_cases b1 : v ≤ 1
              · rw [show v=1 by omega]
                exact set1
              · rw [show v=2 by omega]
                exact set2
            · rw [show v=3 by omega]
              exact set3
          · by_cases b5 : v ≤ 5
            · by_cases b4 : v ≤ 4
              · rw [show v=4 by omega]
                exact set4
              · rw [show v=5 by omega]
                exact set5
            · rw [show v=6 by omega]
              exact set6
        · by_cases b9 : v ≤ 9
          · by_cases b8 : v ≤ 8
            · by_cases b7 : v ≤ 7
              · rw [show v=7 by omega]
                exact set7
              · rw [show v=8 by omega]
                exact set8
            · rw [show v=9 by omega]
              exact set9
          · by_cases b10 : v ≤ 10
            · rw [show v=10 by omega]
              exact set10
            · rw [show v=11 by omega]
              exact set11
      · by_cases b17 : v ≤ 17
        · by_cases b14 : v ≤ 14
          · by_cases b13 : v ≤ 13
            · by_cases b12 : v ≤ 12
              · rw [show v=12 by omega]
                exact set12
              · rw [show v=13 by omega]
                exact set13
            · rw [show v=14 by omega]
              exact set14
          · by_cases b16 : v ≤ 16
            · by_cases b15 : v ≤ 15
              · rw [show v=15 by omega]
                exact set15
              · rw [show v=16 by omega]
                exact set16
            · rw [show v=17 by omega]
              exact set17
        · by_cases b20 : v ≤ 20
          · by_cases b19 : v ≤ 19
            · by_cases b18 : v ≤ 18
              · rw [show v=18 by omega]
                exact set18
              · rw [show v=19 by omega]
                exact set19
            · rw [show v=20 by omega]
              exact set20
          · by_cases b21 : v ≤ 21
            · rw [show v=21 by omega]
              exact set21
            · rw [show v=22 by omega]
              exact set22
    · by_cases b33 : v ≤ 33
      · by_cases b28 : v ≤ 28
        · by_cases b25 : v ≤ 25
          · by_cases b24 : v ≤ 24
            · by_cases b23 : v ≤ 23
              · rw [show v=23 by omega]
                exact set23
              · rw [show v=24 by omega]
                exact set24
            · rw [show v=25 by omega]
              exact set25
          · by_cases b27 : v ≤ 27
            · by_cases b26 : v ≤ 26
              · rw [show v=26 by omega]
                exact set26
              · rw [show v=27 by omega]
                exact set27
            · rw [show v=28 by omega]
              exact set28
        · by_cases b31 : v ≤ 31
          · by_cases b30 : v ≤ 30
            · by_cases b29 : v ≤ 29
              · rw [show v=29 by omega]
                exact set29
              · rw [show v=30 by omega]
                exact set30
            · rw [show v=31 by omega]
              exact set31
          · by_cases b32 : v ≤ 32
            · rw [show v=32 by omega]
              exact set32
            · rw [show v=33 by omega]
              exact set33
      · by_cases b38 : v ≤ 38
        · by_cases b36 : v ≤ 36
          · by_cases b35 : v ≤ 35
            · by_cases b34 : v ≤ 34
              · rw [show v=34 by omega]
                exact set34
              · rw [show v=35 by omega]
                exact set35
            · rw [show v=36 by omega]
              exact set36
          · by_cases b37 : v ≤ 37
            · rw [show v=37 by omega]
              exact set37
            · rw [show v=38 by omega]
              exact set38
        · by_cases b41 : v ≤ 41
          · by_cases b40 : v ≤ 40
            · by_cases b39 : v ≤ 39
              · rw [show v=39 by omega]
                exact set39
              · rw [show v=40 by omega]
                exact set40
            · rw [show v=41 by omega]
              exact set41
          · by_cases b42 : v ≤ 42
            · rw [show v=42 by omega]
              exact set42
            · rw [show v=43 by omega]
              exact set43
  · by_cases b64 : v ≤ 64
    · by_cases b54 : v ≤ 54
      · by_cases b49 : v ≤ 49
        · by_cases b46 : v ≤ 46
          · by_cases b45 : v ≤ 45
            · by_cases b44 : v ≤ 44
              · rw [show v=44 by omega]
                exact set44
              · rw [show v=45 by omega]
                exact set45
            · rw [show v=46 by omega]
              exact set46
          · by_cases b48 : v ≤ 48
            · by_cases b47 : v ≤ 47
              · rw [show v=47 by omega]
                exact set47
              · rw [show v=48 by omega]
                exact set48
            · rw [show v=49 by omega]
              exact set49
        · by_cases b52 : v ≤ 52
          · by_cases b51 : v ≤ 51
            · by_cases b50 : v ≤ 50
              · rw [show v=50 by omega]
                exact set50
              · rw [show v=51 by omega]
                exact set51
            · rw [show v=52 by omega]
              exact set52
          · by_cases b53 : v ≤ 53
            · rw [show v=53 by omega]
              exact set53
            · rw [show v=54 by omega]
              exact set54
      · by_cases b59 : v ≤ 59
        · by_cases b57 : v ≤ 57
          · by_cases b56 : v ≤ 56
            · by_cases b55 : v ≤ 55
              · rw [show v=55 by omega]
                exact set55
              · rw [show v=56 by omega]
                exact set56
            · rw [show v=57 by omega]
              exact set57
          · by_cases b58 : v ≤ 58
            · rw [show v=58 by omega]
              exact set58
            · rw [show v=59 by omega]
              exact set59
        · by_cases b62 : v ≤ 62
          · by_cases b61 : v ≤ 61
            · by_cases b60 : v ≤ 60
              · rw [show v=60 by omega]
                exact set60
              · rw [show v=61 by omega]
                exact set61
            · rw [show v=62 by omega]
              exact set62
          · by_cases b63 : v ≤ 63
            · rw [show v=63 by omega]
              exact set63
            · rw [show v=64 by omega]
              exact set64
    · by_cases b75 : v ≤ 75
      · by_cases b70 : v ≤ 70
        · by_cases b67 : v ≤ 67
          · by_cases b66 : v ≤ 66
            · by_cases b65 : v ≤ 65
              · rw [show v=65 by omega]
                exact set65
              · rw [show v=66 by omega]
                exact set66
            · rw [show v=67 by omega]
              exact set67
          · by_cases b69 : v ≤ 69
            · by_cases b68 : v ≤ 68
              · rw [show v=68 by omega]
                exact set68
              · rw [show v=69 by omega]
                exact set69
            · rw [show v=70 by omega]
              exact set70
        · by_cases b73 : v ≤ 73
          · by_cases b72 : v ≤ 72
            · by_cases b71 : v ≤ 71
              · rw [show v=71 by omega]
                exact set71
              · rw [show v=72 by omega]
                exact set72
            · rw [show v=73 by omega]
              exact set73
          · by_cases b74 : v ≤ 74
            · rw [show v=74 by omega]
              exact set74
            · rw [show v=75 by omega]
              exact set75
      · by_cases b80 : v ≤ 80
        · by_cases b78 : v ≤ 78
          · by_cases b77 : v ≤ 77
            · by_cases b76 : v ≤ 76
              · rw [show v=76 by omega]
                exact set76
              · rw [show v=77 by omega]
                exact set77
            · rw [show v=78 by omega]
              exact set78
          · by_cases b79 : v ≤ 79
            · rw [show v=79 by omega]
              exact set79
            · rw [show v=80 by omega]
              exact set80
        · by_cases b83 : v ≤ 83
          · by_cases b82 : v ≤ 82
            · by_cases b81 : v ≤ 81
              · rw [show v=81 by omega]
                exact set81
              · rw [show v=82 by omega]
                exact set82
            · rw [show v=83 by omega]
              exact set83
          · by_cases b84 : v ≤ 84
            · rw [show v=84 by omega]
              exact set84
            · rw [show v=85 by omega]
              exact set85

end EvenSlope
#print axioms EvenSlope.all_cases
