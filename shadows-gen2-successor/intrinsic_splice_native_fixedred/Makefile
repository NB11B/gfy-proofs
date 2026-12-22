NVCC := /opt/cuda/bin/nvcc

.PHONY: all run clean

all: fixedred_matmul

fixedred_matmul: fixedred_matmul.cu
	$(NVCC) -O3 -std=c++17 -arch=sm_120 fixedred_matmul.cu -lcublas -lcudart -o fixedred_matmul

run: fixedred_matmul
	./fixedred_matmul

clean:
	rm -f fixedred_matmul
