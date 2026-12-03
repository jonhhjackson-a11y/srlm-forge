t 1
task tf(n: int) returns (q: (int, int))
  ensures q == sf(n)
spec fun sf(k: int): (int, int) = (1, 2)
{
  q := sf(n);
}
