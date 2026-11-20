import GeoLean
open GeoLean

example (physical model computed : Int)
    (a : Within physical model 3) (b : Within model computed 2) :
    Within physical computed 2 := Within.compose a b
